// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two-epoch outage, inclusion-list recovery and proof storms use the L1 prover. Other simulations can supply finished checks in memory.
//! A network of five producers with unequal stakes: who wins a slot makes the batch, whoever is away owes nothing, two winners end in one chain,
//! and orders are sealed to a round of the whole committee with nothing asked for first.
//!
//! The nodes run [`NodeCore`] with their logs on disk and the vault runs in LiteSVM.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test --profile measure -p solana-squared-node --test samasika_consensus -- --nocapture

#![cfg(feature = "litesvm-backend")]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_solana_wire::ledger_run::Crossing;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::economics::Prices;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::samasika::{SSQ, StakeTable, Tip, canonical_tip};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Ledger, Moves, Root, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net, solana_key};
use serde_json::Value;
use solana_squared_node::book::{blind_payload, transfer_bits};
use solana_squared_node::cli::{GeneratedCluster, KeygenOptions, bootstrap_l1, generate_cluster_configs};
use solana_squared_node::config::{NetworkManifest, RoleConfig, load_ed25519_signing_key, load_solana_keypair};
use solana_squared_node::core::{Block, BroadcastTarget, NodeCore, NodeEffect, NodeIn, execute_prover_job, vrf_secret};
use solana_squared_node::l1::{InMemoryLiteSvmL1, L1Action, L1Adapter, L1VaultSnapshot, table_of};
use solana_squared_node::net::{MAX_PEER_BODY, PeerEnvelope};
use panzk_zkvm::solana_squared::slot_encrypt::{Release, VoidProof};
use solana_squared_node::purse::PurseToml;
use solana_squared_node::slots::{Asks, Given, Payer, SlotSender, decode_part, encode_part, encode_slot_keys, slot_fees};
use solana_squared_node::wire::{BinWriter, MempoolAction, PeerId, ProverOutput, RpcRequest, RpcResponse, WireMsg, WsEvent, decode_blind_batch, write_sealed_order};

/// The wallet's own light client reads what the light client hands to wallets.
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
#[path = "samasika/agent.rs"]
mod agent;
#[path = "samasika/private.rs"]
mod private;
#[path = "samasika/pace.rs"]
mod pace;
#[path = "samasika/company.rs"]
mod company;
#[path = "samasika/settlers.rs"]
mod settlers;
#[path = "samasika/standing.rs"]
mod standing;
mod trader;
#[allow(dead_code)]
#[path = "netsim/scenario.rs"]
mod scenario;
#[path = "samasika/storm.rs"]
mod storm;
#[path = "samasika/fast_clock.rs"]
mod fast_clock;
#[path = "samasika/two_gear.rs"]
mod two_gear;
#[path = "samasika/breaks.rs"]
mod breaks;
#[path = "samasika/refunds.rs"]
mod refunds;
#[path = "samasika/away.rs"]
mod away;

use scenario::Weather;

const TICK: u64 = 50;
const ROUND_TIMEOUT_MS: u64 = 1_200;
/// Milliseconds of one of L1's slots, and L1's slots in one of the producers'. One in forty is won, so there is a batch every four seconds.
const L1_SLOT: u64 = 100;
const SLOT: u64 = 1;
/// In least bonds.
const STAKES: [u64; 5] = [400, 250, 200, 100, 50];
const BOND: u64 = 1_000_000_000_000;
const SOL: u64 = 1_000_000_000;
const PLAIN: Root = [7, 0, 0, 0];
const USERS: usize = 6;
/// What each producer has to pay Solana with.
const PURSE: u64 = 1_000 * SOL;

fn user(n: usize) -> SigningKey {
    SigningKey::from_bytes(&[n as u8 + 0x40; 32])
}

fn address(k: &SigningKey) -> [u8; 32] {
    k.verifying_key().to_bytes()
}

/// The blocks that `n` has seen locked.
fn locked(n: &NodeCore) -> &[Block] {
    let k = n.chain().unwrap();
    &k.blocks()[..k.locked().saturating_sub(k.first()) as usize]
}

/// Producers with these stakes, in a directory of `dir`.
fn options(stakes: &[u64], max_seqs: u64, seats: u32, dir: &std::path::Path) -> KeygenOptions {
    // The partition and recovery cases advance L1 by two whole epochs.
    // A vault must still be live when the quorum returns.
    KeygenOptions { lease_slots: 100, no_lattice_tibe: true, max_seqs, provers: 1, producers: stakes.to_vec(), seats, slot_len: SLOT,
        wind_slots: 3 * SSQ.slots_per_epoch * SLOT, ..KeygenOptions::new(dir.join("net")) }
}

/// A prevote of a member that knew no quorum's prevotes for its number: the block, and the blocks that had reached the member by then.
struct Pick {
    number: u64,
    member: u32,
    block: Root,
    heard: BTreeSet<Root>,
}

enum Event {
    Packet { from: PeerId, to: PeerId, msg: WireMsg },
    Give(PeerId, NodeIn),
    /// A node goes down, with or without a torn log, for so long, and starts again.
    Down(PeerId, bool, u64),
    Up(PeerId),
    /// A node's transaction gets to L1, and whether the node hears what came of it.
    Lands(PeerId, L1Action, bool),
}

struct Sim {
    made: GeneratedCluster,
    manifest: NetworkManifest,
    dir: tempfile::TempDir,
    l1: InMemoryLiteSvmL1,
    /// The same with the key of each producer, which pays for what that one does there.
    purses: Vec<InMemoryLiteSvmL1>,
    nodes: BTreeMap<PeerId, Option<NodeCore>>,
    /// Nodes that nothing reaches and that reach nobody.
    apart: BTreeSet<PeerId>,
    queue: BTreeMap<(u64, u64), Event>,
    count: u64,
    now: u64,
    replies: BTreeMap<u64, Result<Value, String>>,
    asked: u64,
    alerts: Vec<(PeerId, String)>,
    acts: Vec<(PeerId, String, Result<u64, String>)>,
    prove: bool,
    proved: BTreeSet<u64>,
    /// By slot: who made what block, as it was first sent.
    proposed: BTreeMap<u64, BTreeMap<[u8; 32], Block>>,
    rng: u64,
    /// Of a hundred packets, how many are lost, and how many come twice.
    lost: u64,
    twice: u64,
    /// A producer that asks for votes for each of its blocks in a round far ahead as well: whoever voted there would vote in none for a long time.
    jumps: Option<PeerId>,
    /// A producer that signs another block for each slot it wins.
    doubles: Option<SigningKey>,
    /// A staker that signs another statement for each number it signs, and sends that one to half of the others.
    sign_twice: Option<SigningKey>,
    /// Nodes that reach only each other, and are reached by no other.
    split: BTreeSet<PeerId>,
    /// By the number of the block that was voted on: its batch's root.
    locked: BTreeMap<u64, [u8; 50]>,
    /// By the number of the votes: that of the block, the round, the members in it, and when it was first shown; and every vote as it was first sent, by number: when, the member, the round, the phase and the batch.
    locks: BTreeMap<u64, (u64, u64, Vec<u32>, u64)>,
    cast: BTreeMap<u64, Vec<(u64, u32, u64, bool, String)>>,
    slot_proofs: Vec<(Duration, usize)>,
    /// The proofs of won slots are kept back until two producers have one for the same number, and then come at once.
    hold: bool,
    held: Vec<(PeerId, u64, NodeIn)>,
    /// The slots of those that came at once.
    together: BTreeSet<u64>,
    /// The proofs of won slots are kept back until [`Sim::give`].
    keep: bool,
    /// A producer that has proofs checked beside its state machine, as a node that is a process does, and the milliseconds that it takes.
    beside: Option<(PeerId, u64)>,
    /// Producers whose letters are kept back, and those letters.
    silent: BTreeSet<PeerId>,
    letters: Vec<(PeerId, PeerId, WireMsg)>,
    /// A node that hears of every block and of no block's batch.
    unread: Option<PeerId>,
    /// By member: the blocks that reached it, by their headers' roots.
    heard: BTreeMap<u32, BTreeMap<Root, Block>>,
    picks: Vec<Pick>,
    /// The ticket of an order under slot encryption that the first member is told is void, once, in place of what its batch's part says.
    frames: Option<u32>,
    /// What a node refused of a batch's part.
    refused: Vec<(PeerId, String)>,
    /// So many of the next evidences for L1 are lost on their way.
    evidence_lost: u32,
    /// What seats sealed and opened of batches' inputs.
    seals: private::Seals,
    /// The longest delay of a message, if a scenario says it, and what else that does to the network.
    delay: Option<u64>,
    // One ballot per epoch, number, absolute round, seat and phase across both gears.
    ballots: BTreeMap<(u64, u64, u64, u32, u8), [u8; 50]>,
    fixed_link_ms: Option<u64>,
    l1_slot_ms: u64,
    weather: Weather,
    /// How often each node asked another for a batch, and for the chain.
    questions: BTreeMap<PeerId, [u64; 2]>,
    /// The bytes of the longest message that was sent.
    longest: usize,
    /// Who does not follow the protocol, and how, beside the three above.
    wrong: BTreeMap<PeerId, scenario::Wrong>,
    hands: BTreeMap<PeerId, scenario::Hands>,
    /// What every producer that comes up settles for nothing.
    purse: Option<PurseToml>,
    /// Who signed two blocks of a slot or two statements of a number when nothing was lost, so that whoever watches has both.
    signed_two: BTreeSet<[u8; 32]>,
    /// A node that no certified batch reaches.
    no_strips: Option<PeerId>,
    /// When the last vote that was sent is read.
    votes_fly: u64,
    /// A producer that breaks the rules, and what it does to its batches.
    bends: Option<(PeerId, fn(&mut solana_squared_node::book::PublicPart))>,
    /// Proofs and settlements take as long as they do on a validator, if a scenario says so.
    pace: Option<pace::Pace>,
}

impl Sim {
    fn new() -> Self {
        Self::of(96)
    }

    fn proving(max_seqs: u64) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let mut o = options(&STAKES, max_seqs, 5, dir.path());
        o.lease_slots = KeygenOptions::new(dir.path()).lease_slots;
        o.no_lattice_tibe = false;
        Self::with_prover(dir, o, None, true)
    }

    fn of(max_seqs: u64) -> Self {
        Self::with(max_seqs, None)
    }

    fn with(max_seqs: u64, behind: Option<(u64, usize)>) -> Self {
        Self::seated(max_seqs, behind, 5)
    }

    /// `behind`: somebody who runs no node has staked so many least bonds behind that producer from the start. `seats`: among how many the keys of
    /// slot encryption are shared out.
    fn seated(max_seqs: u64, behind: Option<(u64, usize)>, seats: u32) -> Self {
        Self::staked(&STAKES, max_seqs, behind, seats)
    }

    fn staked(stakes: &[u64], max_seqs: u64, behind: Option<(u64, usize)>, seats: u32) -> Self {
        Self::beginning(stakes, max_seqs, behind, seats, 0)
    }

    /// `agent_lamports`: what the agent has that the network begins with. With none it begins without one.
    fn beginning(stakes: &[u64], max_seqs: u64, behind: Option<(u64, usize)>, seats: u32, agent_lamports: u64) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions { agent_lamports, ..options(stakes, max_seqs, seats, dir.path()) };
        Self::configured(dir, o, behind)
    }

    fn configured(dir: tempfile::TempDir, o: KeygenOptions, behind: Option<(u64, usize)>) -> Self {
        Self::with_prover(dir, o, behind, false)
    }

    fn with_prover(dir: tempfile::TempDir, o: KeygenOptions, behind: Option<(u64, usize)>, prove: bool) -> Self {
        Self::with_checkpoints(dir, o, behind, prove, None)
    }

    fn with_checkpoints(dir: tempfile::TempDir, o: KeygenOptions, behind: Option<(u64, usize)>, prove: bool, every: Option<std::num::NonZeroU64>) -> Self {
        let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").expect("SOLANA_SQUARED_SBF_SO names solana_squared_sbf.so");
        let stakes = &o.producers;
        let t = Instant::now();
        let (made, prove) = storm::made(&o, prove);
        println!("keys and configurations: {:.2?}, L1 proof verification: {prove}", t.elapsed());
        let mut manifest = made.manifest.clone();
        if let Some(every) = every {
            manifest.whole_every = every;
        }
        let mut accounts: Vec<(Root, Account)> = manifest.genesis_ledger().unwrap().accounts().map(|(k, a)| (*k, a.clone())).collect();
        for pk in (0..USERS).map(user).map(|u| address(&u)) {
            let v = VkAccount { vk: wide(&vk_of(&VkDesc::Signer(pk))), floor: None, commitment: wide(&PLAIN), port: vec![(0, 0)], nonce: 0 };
            accounts.push((key_of(&pk), Account::Vk(v)));
        }
        manifest.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
        let l1 = bootstrap_l1(&manifest, &std::fs::read(so).unwrap(), &made.keys_dir).unwrap();
        if let Some((stake, i)) = behind {
            let k = user(50);
            l1.rpc.give_dregg(&manifest, &address(&k), stake * BOND).unwrap();
            l1.airdrop(&address(&k), SOL).unwrap();
            let key = Arc::new(solana_keypair::Keypair::new_from_array(k.to_bytes()));
            let to = manifest.producers.as_ref().unwrap().keys().unwrap()[i];
            InMemoryLiteSvmL1::new(l1.rpc.clone(), &manifest, None, Some(key)).unwrap().stake_behind(stake * BOND, &vrf_secret(&k).public().0, &to).unwrap();
        }
        for u in (0..USERS).map(user) {
            l1.deposit(100 * SOL, &solana_key(&address(&u)), None).unwrap();
        }
        let purses = (0..stakes.len()).map(|i| {
            let name = if i == 0 { "operator.key".into() } else { format!("producer-{i}.key") };
            let key = |name: &str| Arc::new(load_solana_keypair(made.keys_dir.join(name)).unwrap());
            // The first has a key for this alone, and the others pay with their own (`deploy`).
            let payer = key(if i == 0 { "payer.key" } else { &name });
            l1.airdrop(&payer.to_bytes()[32..].try_into().unwrap(), PURSE).unwrap();
            InMemoryLiteSvmL1::new(l1.rpc.clone(), &manifest, Some(payer), Some(key(&name))).unwrap()
        }).collect();
        let mut s = Sim {
            made, manifest, dir, l1, purses, nodes: BTreeMap::new(), apart: BTreeSet::new(), queue: BTreeMap::new(), count: 0, now: 0, replies: BTreeMap::new(), asked: 0,
            alerts: vec![], acts: vec![], prove, proved: BTreeSet::new(), proposed: BTreeMap::new(), rng: 1, lost: 0, twice: 0, jumps: None, doubles: None, sign_twice: None, split: BTreeSet::new(), locked: BTreeMap::new(), locks: BTreeMap::new(), cast: BTreeMap::new(), slot_proofs: vec![], hold: false, held: vec![], together: BTreeSet::new(),
            keep: false, beside: None, silent: BTreeSet::new(), letters: vec![], unread: None, heard: BTreeMap::new(), picks: vec![], frames: None, refused: vec![], questions: BTreeMap::new(), evidence_lost: 0, seals: private::Seals::default(),
            delay: None, ballots: BTreeMap::new(), fixed_link_ms: None, l1_slot_ms: L1_SLOT, weather: Weather::default(), longest: 0, wrong: BTreeMap::new(), hands: BTreeMap::new(), signed_two: BTreeSet::new(), no_strips: None, votes_fly: 0, bends: None, purse: None, pace: None,
        };
        let t = Instant::now();
        let n = stakes.len() as u32;
        let all = (0..n).map(PeerId::Committee).chain((0..n).map(PeerId::Producer)).chain((0..s.made.provers.len() as u32).map(PeerId::Prover)).chain([PeerId::Watchtower(0), PeerId::LightClient(0)]);
        let all: Vec<_> = all.collect();
        all.into_iter().for_each(|p| s.up(p));
        println!("{} nodes: {:.2?}", s.nodes.len(), t.elapsed());
        s
    }

    fn open_node(&self, p: PeerId, wal_dir: std::path::PathBuf) -> NodeCore {
        self.open_with_fees(p, wal_dir, false)
    }

    fn open_with_fees(&self, p: PeerId, wal_dir: std::path::PathBuf, share: bool) -> NodeCore {
        let path = match p {
            PeerId::Producer(i) => &self.made.producers[i as usize],
            PeerId::Committee(i) => &self.made.committee[i as usize],
            PeerId::Prover(i) => &self.made.provers[i as usize],
            PeerId::Watchtower(_) => &self.made.watchtower,
            _ => &self.made.light_client,
        };
        let mut cfg = RoleConfig { wal_dir, poll_interval_ms: TICK, round_timeout_ms: ROUND_TIMEOUT_MS, ..RoleConfig::load(path).unwrap() };
        if matches!(p, PeerId::Producer(_)) {
            cfg.purse = self.purse;
            cfg.provers_share_fees |= share;
        }
        // A producer takes the keys of the faucet and of the house from beside its own, and the key files of all are made in one directory. Here as on hosts of their own, the first alone has those two.
        if let (PeerId::Producer(1..), Some(own)) = (p, &mut cfg.secret_key_file) {
            let host = self.dir.path().join(format!("{p:?}.keys"));
            std::fs::create_dir_all(&host).unwrap();
            let there = host.join(own.file_name().unwrap());
            std::fs::copy(&own, &there).unwrap();
            *own = there;
        }
        let mut node = if self.prove {
            NodeCore::open(&cfg, &self.manifest)
        } else {
            NodeCore::open_simulation(&cfg, &self.manifest, |env| solana_squared_node::book::DeskState::genesis(env, &self.manifest))
        }.unwrap_or_else(|e| panic!("{p:?} does not come up: {e}"));
        assert_eq!(node.peer_id, p);
        if let Some((_, how)) = self.bends.filter(|b| b.0 == p) {
            node.bends_its_batches(how);
        }
        node
    }

    fn up(&mut self, p: PeerId) {
        let node = self.open_node(p, self.dir.path().join(format!("{p:?}")));
        self.nodes.insert(p, Some(node));
        self.weather.starts(p, self.now);
        let l1 = self.seen(p);
        self.feed(p, NodeIn::L1Observed(l1));
    }

    fn at(&mut self, when: u64, e: Event) {
        self.count += 1;
        self.queue.insert((when, self.count), e);
    }

    fn see(&mut self, msg: &WireMsg) {
        let raw = |s: &str| hex::decode(s).unwrap();
        match msg {
            WireMsg::ProposeBlock { block_hex: b, .. } => {
                let b = Block::from_bytes(&raw(b)).unwrap();
                let was = self.proposed.entry(b.slot()).or_default().entry(b.producer).or_insert_with(|| b.clone());
                assert_eq!(was.batch, b.batch, "a producer made two blocks in slot {}", b.slot());
            }
            WireMsg::LockedBlock { lock_cert_hex, block_hex, .. } => {
                let (b, c) = (Block::from_bytes(&raw(block_hex)).unwrap(), solana_squared_node::wire::decode_blind_cert(&raw(lock_cert_hex)).unwrap());
                let (number, round) = (c.ballot.lane.seq, c.ballot.lane.round);
                let by = (b.seq, round, c.votes.iter().map(|v| v.0.member).collect::<Vec<_>>(), self.now);
                assert_eq!(c.ballot.batch, b.batch);
                let was = self.locked.insert(b.seq, b.batch);
                let one = was.is_none_or(|w| w == b.batch) && self.locks.get(&number).is_none_or(|l| l.0 == b.seq) && self.locks.range(number + 1..b.seq + 1).next().is_none();
                assert!(one, "two locks at {number}: {by:?}, and {:?}; votes {:?}", self.locks, self.votes(number));
                self.locks.entry(number).or_insert(by);
            }
            WireMsg::CastVote { vote_wire_hex } => {
                let v = solana_squared_node::wire::decode_vote(&raw(vote_wire_hex)).unwrap();
                let l = v.ballot.lane;
                let key = (l.epoch, l.seq, l.round, v.signed.member, v.ballot.phase as u8);
                if let Some(was) = self.ballots.insert(key, v.ballot.batch) {
                    assert_eq!(was, v.ballot.batch, "conflicting ballots at {key:?}");
                }
                let all = self.cast.entry(l.seq).or_default();
                let of = (v.signed.member, l.round, v.ballot.phase as u8 == 1, hex::encode(&v.ballot.batch[..4]));
                if all.iter().all(|a| (a.1, a.2, a.3, &a.4) != (of.0, of.1, of.2, &of.3)) {
                    all.push((self.now, of.0, of.1, of.2, of.3));
                    self.pick(l.seq, of.0, of.2, &v.ballot.batch);
                }
            }
            _ => {}
        }
    }

    /// Member `member` votes for `batch` for the first time.
    fn pick(&mut self, number: u64, member: u32, locks: bool, batch: &[u8; 50]) {
        let node = self.nodes.get(&PeerId::Committee(member)).and_then(Option::as_ref);
        let free = !locks && node.and_then(|n| n.chain()).is_some_and(|k| k.voting() == Some(number) && k.polka().is_none());
        let Some(heard) = self.heard.get(&member).filter(|_| free) else { return };
        if let Some(block) = heard.iter().find(|b| b.1.batch == *batch).map(|b| *b.0) {
            self.picks.push(Pick { number, member, block, heard: heard.keys().copied().collect() });
        }
    }

    /// `msg` reaches member `member`.
    fn hears(&mut self, member: u32, msg: &WireMsg) {
        let blocks: &[String] = match msg {
            WireMsg::ProposeBlock { block_hex, .. } | WireMsg::LockedBlock { block_hex, .. } => std::slice::from_ref(block_hex),
            WireMsg::ChainBlocks { blocks_hex, .. } => blocks_hex,
            _ => return,
        };
        let of = self.heard.entry(member).or_default();
        for b in blocks.iter().filter_map(|b| Block::from_bytes(&hex::decode(b).ok()?)) {
            of.entry(b.header.root()).or_insert_with(|| b.unproved());
        }
    }

    /// Let producer `p` have the proof that is kept back for it.
    fn give(&mut self, p: PeerId) {
        let (now, rest) = std::mem::take(&mut self.held).into_iter().partition::<Vec<_>, _>(|h| h.0 == p);
        self.held = rest;
        now.into_iter().for_each(|(p, _, done)| self.at(self.now + 150, Event::Give(p, done)));
    }

    /// The blocks of number `seq` that producer `p` has sent or tried to.
    fn made(&self, p: PeerId, seq: u64) -> Option<Block> {
        let PeerId::Producer(i) = p else { return None };
        let k = key(self, i as usize);
        self.proposed.values().filter_map(|b| b.get(&k)).find(|b| b.seq == seq).cloned()
    }

    fn votes(&self, seq: u64) -> &[(u64, u32, u64, bool, String)] {
        self.cast.get(&seq).map_or(&[], |v| v)
    }

    /// The batch's part with the order of `ticket` called void, where the part has keys for another order that is.
    fn framed(ticket: u32, msg: &WireMsg) -> Option<WireMsg> {
        let WireMsg::CertifySettledBatch { sequencing, .. } = msg else { return None };
        let b = decode_blind_batch(&hex::decode(&sequencing.batch_wire_hex).ok()?)?;
        let at = b.slotted().position(|o| o.ticket == ticket)?;
        let mut part = decode_part(&hex::decode(sequencing.slot_part_hex.as_ref()?).ok()?)?;
        if !matches!(part.proof, VoidProof::KeySet(_)) || part.tapes[at].take().is_none() {
            return None;
        }
        let mut framed = msg.clone();
        let WireMsg::CertifySettledBatch { sequencing, .. } = &mut framed else { unreachable!() };
        std::sync::Arc::make_mut(sequencing).slot_part_hex = Some(hex::encode(encode_part(&part)));
        Some(framed)
    }

    fn send(&mut self, from: PeerId, to: PeerId, msg: WireMsg) {
        let asked = self.questions.entry(from).or_default();
        asked[0] += u64::from(matches!(msg, WireMsg::FetchBody { .. }));
        asked[1] += u64::from(matches!(msg, WireMsg::FetchChain { .. }));
        if self.apart.contains(&from) || self.apart.contains(&to) || self.split.contains(&from) != self.split.contains(&to) || self.weather.parts(from, to) {
            return;
        }
        if self.no_strips == Some(to) && matches!(msg, WireMsg::PublishDaStrip { .. }) {
            return;
        }
        if matches!(msg, WireMsg::Settles { .. }) && self.pace.as_ref().is_some_and(|x| x.old.contains(&from) || x.old.contains(&to)) {
            return;
        }
        if self.silent.contains(&from) {
            return self.letters.push((from, to, msg));
        }
        let msg = match msg {
            msg if self.unread != Some(to) => msg,
            WireMsg::BatchBody { .. } => return,
            WireMsg::ProposeBlock { number, round, block_hex, polka_hex, proof, .. } => WireMsg::ProposeBlock { number, round, block_hex, body: None, polka_hex, proof },
            WireMsg::LockedBlock { lock_cert_hex, block_hex, .. } => WireMsg::LockedBlock { lock_cert_hex, block_hex, body: None },
            msg => msg,
        };
        let members = self.nodes.keys().filter(|p| matches!(p, PeerId::Committee(_))).count() as u32;
        if self.weather.keeps(from) && matches!(msg, WireMsg::TicketReleaseReply { .. }) {
            return;
        }
        let msg = match self.wrong.get(&from).copied() {
            Some(w) => match w.sends(self.hands.get(&from), to, members, msg) {
                Some(m) => m,
                None => return,
            },
            None => msg,
        };
        let framed = self.frames.filter(|_| to == PeerId::Committee(0)).and_then(|t| Self::framed(t, &msg));
        self.frames = self.frames.filter(|_| framed.is_none());
        // As the daemons send it: a message that does not fit, or does not read, arrives nowhere.
        let body = serde_json::to_vec(&PeerEnvelope { from, msg: framed.unwrap_or(msg) }).unwrap();
        assert!(body.len() <= MAX_PEER_BODY, "a message of {from:?} to {to:?} has {} bytes, and no peer takes it: {}", body.len(), String::from_utf8_lossy(&body[..300]));
        let msg = serde_json::from_slice::<PeerEnvelope>(&body).unwrap_or_else(|e| panic!("a message of {from:?} to {to:?} does not read: {e}")).msg;
        self.longest = self.longest.max(body.len());
        if self.below(100) < self.lost {
            return;
        }
        for _ in 0..1 + u64::from(self.below(100) < self.twice) {
            let reaches = self.now + self.weather.slowness(to) + self.fixed_link_ms.unwrap_or_else(|| 1 + self.below(self.delay.unwrap_or(20 + 4 * self.lost)));
            let when = self.weather.read((from, to), reaches, &msg, body.len());
            if matches!(msg, WireMsg::CastVote { .. }) {
                self.votes_fly = self.votes_fly.max(when);
            }
            self.at(when, Event::Packet { from, to, msg: msg.clone() });
        }
    }

    fn below(&mut self, n: u64) -> u64 {
        self.rng = self.rng.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (self.rng >> 33) % n
    }

    fn feed(&mut self, p: PeerId, input: NodeIn) {
        let Some(node) = self.nodes.get_mut(&p).and_then(Option::as_mut) else { return };
        let effects = node.handle(input).unwrap_or_else(|e| {
            if std::env::var_os("CHAOS_LOG").is_some() {
                println!("{:>7} {p:?} refused: {e}", self.now);
            }
            if e.contains("key part") {
                self.refused.push((p, e));
            }
            vec![]
        });
        for e in effects {
            self.carry(p, e);
        }
    }

    fn carry(&mut self, p: PeerId, e: NodeEffect) {
        match e {
            NodeEffect::Check { id, jobs } => {
                let ms = self.beside.filter(|b| b.0 == p).unwrap_or_else(|| panic!("{p:?} checks by itself: {jobs:?}")).1;
                jobs.run();
                self.at(self.now + ms, Event::Give(p, NodeIn::Checked { id }));
            }
            NodeEffect::Sitting(s) => panic!("a vault of stakers has no seats that change hands: {s:?}"),
            NodeEffect::MakeKeys(job) => {
                assert!(job.slab.is_some(), "a vault of stakers has no committee that hands over: {job:?}");
                self.at(self.now + 500, Event::Give(p, NodeIn::KeysMade(job.run().unwrap())));
            }
            NodeEffect::Send { to, msg } => {
                self.see(&msg);
                self.seals.sent(p, to, &msg);
                self.send(p, to, msg);
            }
            NodeEffect::Broadcast { target, msg } => {
                self.see(&msg);
                let is = |q: &PeerId| match target {
                    BroadcastTarget::AllCommittee => matches!(q, PeerId::Committee(_)),
                    BroadcastTarget::AllProducers => matches!(q, PeerId::Producer(_)),
                    BroadcastTarget::AllProvers => matches!(q, PeerId::Prover(_)),
                    BroadcastTarget::AllWatchtowers => matches!(q, PeerId::Watchtower(_)),
                    BroadcastTarget::AllLightClients => matches!(q, PeerId::LightClient(_)),
                };
                let to: Vec<PeerId> = self.nodes.keys().copied().filter(|q| *q != p && is(q)).collect();
                if let (true, WireMsg::ProposeBlock { number, round, block_hex, body, .. }) = (self.jumps == Some(p), &msg) {
                    let ahead = WireMsg::ProposeBlock { number: *number, round: round + 10_000, block_hex: block_hex.clone(), body: body.clone(), polka_hex: None, proof: None };
                    to.iter().for_each(|q| self.send(p, *q, ahead.clone()));
                }
                let other = self.sign_twice.as_ref().and_then(|k| second_statement(k, &msg));
                if self.lost == 0 && other.is_some() {
                    self.signed_two.extend(self.sign_twice.as_ref().map(address));
                }
                other.into_iter().for_each(|m| to.iter().step_by(2).for_each(|q| self.send(p, *q, m.clone())));
                let rival = self.doubles.clone().and_then(|k| self.rival(p, &k, &msg));
                if self.lost == 0 && matches!(target, BroadcastTarget::AllCommittee) {
                    let key = if rival.is_some() { self.doubles.as_ref() } else { None };
                    self.signed_two.extend(key.map(address));
                }
                to.iter().for_each(|q| self.send(p, *q, msg.clone()));
                rival.into_iter().for_each(|m| to.iter().for_each(|q| self.send(p, *q, m.clone())));
                if self.seals.told(p, &msg) {
                    self.nodes.insert(p, None);
                }
            }
            NodeEffect::RpcReply { req_id, resp } => {
                let r = if let RpcResponse::Ok(v) = resp { Ok(v) } else if let RpcResponse::Err(e) = resp { Err(e) } else { unreachable!() };
                assert!(self.replies.insert(req_id, r).is_none(), "a request answered twice");
            }
            NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, detail }) => {
                if std::env::var_os("CHAOS_LOG").is_some() {
                    println!("{:>7} {p:?} says {kind}: {detail}", self.now);
                }
                self.alerts.push((p, kind));
            }
            NodeEffect::WsBroadcast(_) | NodeEffect::Proofs(_) => {}
            NodeEffect::RunProverJob(job) => {
                let profile = self.manifest.bin_profile();
                let make = || -> ProverOutput { execute_prover_job(&job, profile, 0, false).unwrap() };
                let (ms, output) = if let Some(x) = &mut self.pace { x.proves(&job, make) } else { (200, make()) };
                self.at(self.now + ms, Event::Give(p, NodeIn::ProverCompleted(output)));
            }
            NodeEffect::LookAtL1 => {
                let l1 = self.seen(p);
                self.at(self.now + 50, Event::Give(p, NodeIn::L1Observed(l1)));
            }
            NodeEffect::ProveSlot(m) => {
                let t = Instant::now();
                let proof = m.prove();
                self.slot_proofs.push((t.elapsed(), proof.as_ref().map_or(0, |p| p.proof.to_bytes().len())));
                let done = NodeIn::SlotProved { seq: m.seq, slot: m.slot(), proof };
                if self.keep {
                    return self.held.push((p, m.seq, done));
                }
                if !self.hold {
                    return self.at(self.now + 150, Event::Give(p, done));
                }
                self.held.push((p, m.seq, done));
                if self.held.iter().filter(|h| h.1 == m.seq).map(|h| h.0).collect::<BTreeSet<_>>().len() > 1 {
                    self.hold = false;
                    for (p, seq, done) in std::mem::take(&mut self.held) {
                        if let NodeIn::SlotProved { slot, .. } = &done {
                            self.together.extend((seq == m.seq).then_some(*slot));
                        }
                        self.at(self.now + 150, Event::Give(p, done));
                    }
                }
            }
            NodeEffect::SubmitL1(a) => {
                if self.apart.contains(&p) {
                    return;
                }
                if self.evidence_lost > 0 && matches!(a, L1Action::Slash { .. }) {
                    self.evidence_lost -= 1;
                    return;
                }
                if self.pace.is_none() {
                    return self.submits(p, a);
                }
                self.queues(p, a);
            }
        }
    }

    /// L1 carries out `a` of node `p`.
    fn lands(&mut self, p: PeerId, a: &L1Action, answered: bool) {
        let l1 = if let PeerId::Producer(i) = p { &self.purses[i as usize] } else { &self.l1 };
        let r = if self.prove { l1.execute_action(a) } else { l1.simulate_action(a) };
        if let (Ok(_), L1Action::SettleTrustlessProof { header, between, .. }) = (&r, a) {
            self.proved.extend(header.seq - between.len() as u64..=header.seq);
        }
        let name = format!("{a:?}").split([' ', '{', '(']).next().unwrap().to_string();
        if std::env::var_os("CHAOS_LOG").is_some() {
            println!("{:>7} {p:?} {name}: {r:?}", self.now);
        }
        if !matches!(a, L1Action::Tidy) {
            self.acts.push((p, name, r));
        }
        if answered {
            let seen = self.seen(p);
            self.feed(p, NodeIn::L1Observed(seen));
        }
    }

    /// Another batch for the slot of the proposal `msg` that `p` makes, with a block that `key` signs.
    fn rival(&self, p: PeerId, key: &SigningKey, msg: &WireMsg) -> Option<WireMsg> {
        let WireMsg::ProposeBlock { number, round, block_hex, .. } = msg else { return None };
        let first = Block::from_bytes(&hex::decode(block_hex).unwrap()).unwrap();
        if first.producer != address(key) {
            return None;
        }
        let block = self.nodes[&p].as_ref()?.chain()?.rival(key, &first, ([0x99; 50], first.pair, [9; 50]));
        if first.fast_view.is_some() {
            // Nobody reads a scheduled proposal without the proof of its view. A signed header is evidence however it comes, so it goes as one of the chain.
            return Some(WireMsg::ChainBlocks { blocks_hex: vec![hex::encode(block.to_bytes())], locks_hex: vec![], begins: false });
        }
        Some(WireMsg::ProposeBlock { number: *number, round: *round, block_hex: hex::encode(block.to_bytes()), body: None, polka_hex: None, proof: None })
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
                        if let (PeerId::Committee(m), Some(Some(_))) = (to, self.nodes.get(&to)) {
                            self.hears(m, &msg);
                        }
                        self.hands.get_mut(&to).into_iter().for_each(|h| h.hears(&msg));
                        if self.wrong.get(&to).is_none_or(|w| w.reads(&msg)) {
                            self.feed(to, NodeIn::Net { from, msg });
                        }
                    }
                    Event::Give(p, input) => self.feed(p, input),
                    Event::Down(p, torn, ms) => self.falls(p, torn, ms),
                    Event::Up(p) if self.nodes[&p].is_none() => self.up(p),
                    Event::Up(_) => {}
                    Event::Lands(p, a, answered) => {
                        if self.pace.is_none() {
                            self.lands(p, &a, answered);
                        } else {
                            self.ends(p, &a);
                        }
                    }
                }
            }
            self.now = tick;
            if self.now % self.l1_slot_ms == 0 {
                self.l1.warp_slots(1).unwrap();
            }
            self.weather.look(self.l1.observe_vault().unwrap());
            for p in self.nodes.keys().copied().collect::<Vec<_>>() {
                let l1 = self.seen(p);
                let l1_slot = l1.slot;
                if self.pace.as_ref().map_or(self.now % self.l1_slot_ms == 0, |x| x.looks(p, self.now)) {
                    self.feed(p, NodeIn::L1Observed(l1));
                }
                self.feed(p, NodeIn::Tick { now_ms: self.weather.clock(p, self.now), l1_slot });
            }
        }
    }

    fn until(&mut self, what: &str, most: u64, done: impl Fn(&Self) -> bool) {
        let end = self.now + most;
        while !done(self) {
            if self.now >= end {
                let of: Vec<String> = self.live().map(|(p, n)| format!("{p:?}: {}", n.status())).collect();
                panic!("{what}: not in {most} ms; L1 is at {}\n{}", self.l1.observe_vault().unwrap().seq, of.join("\n"));
            }
            self.run(TICK);
        }
    }

    /// Let L1's clock go to the first of its slots that is in slot `slot` of the producers.
    fn jump(&mut self, slot: u64) {
        let v = self.l1.observe_vault().unwrap();
        self.l1.warp_slots((v.genesis + slot * v.slot_len).checked_sub(v.slot).expect("a slot to come")).unwrap();
    }

    fn live(&self) -> impl Iterator<Item = (PeerId, &NodeCore)> {
        self.nodes.iter().filter(|n| !self.apart.contains(n.0)).filter_map(|(p, n)| Some((*p, n.as_ref()?)))
    }

    fn producer(&self, i: u32) -> &NodeCore {
        self.nodes[&PeerId::Producer(i)].as_ref().unwrap()
    }

    fn blocks(&self) -> &[Block] {
        locked(self.producer(0))
    }

    /// The tickets of the orders in the batch of number `seq`, as its members got it.
    fn tickets(&self, seq: u64) -> Vec<u32> {
        self.body(seq).blind.orders.iter().map(|o| o.ticket).collect()
    }

    fn body(&self, seq: u64) -> solana_squared_node::core::Body {
        self.body_there(seq).expect("somebody has the batch")
    }

    /// The same, or `None` when all have let go of it, as they do once L1 has settled it.
    fn body_there(&self, seq: u64) -> Option<solana_squared_node::core::Body> {
        let root = self.blocks()[seq as usize].batch;
        self.live().find_map(|(_, n)| n.body(&root)).map(|b| b.into_owned())
    }

    fn settled(&self) -> u64 {
        self.l1.observe_vault().unwrap().seq
    }

    /// What is locked is one chain, and the states after it are one, for all that are up and reached.
    fn agree(&self) -> bool {
        let roots: BTreeSet<Root> = self.live().filter(|n| !matches!(n.0, PeerId::Prover(_))).map(|n| locked(n.1).last().map_or([0; 4], |b| b.header.root())).collect();
        let states: BTreeSet<Vec<u8>> = self.live().filter_map(|n| n.1.head()).map(|h| h.ledger.commitment().to_vec()).collect();
        let open = self.live().filter_map(|n| Some((n.1.head()?.seq, n.1.chain()?.locked()))).all(|(head, locked)| head == locked);
        roots.len() == 1 && states.len() == 1 && open
    }

    fn ask(&mut self, to: PeerId, req: RpcRequest) -> u64 {
        self.asked += 1;
        let id = self.asked;
        self.feed(to, NodeIn::ClientRpc { req_id: id, req });
        id
    }

    fn account(&self, u: &SigningKey) -> VkAccount {
        self.producer(0).head().unwrap().ledger.get(&key_of(&address(u))).unwrap().as_vk().unwrap().clone()
    }

    fn lamports(&self, u: &SigningKey) -> u64 {
        net(&self.account(u).port, NATIVE) as u64
    }

    /// `u` sends `lamports` to `to` on L1, `later` updates of its account from now.
    fn pay(&self, u: &SigningKey, to: [u8; 32], lamports: u64, later: u64) -> MempoolAction {
        let n = self.producer(0);
        self.pay_by(n, n.head().unwrap().ledger.slot + 1, u, to, lamports, later)
    }

    /// The same by the ledger that `n` has, signed for its slot `slot`.
    fn pay_by(&self, n: &NodeCore, slot: u64, u: &SigningKey, to: [u8; 32], lamports: u64, later: u64) -> MempoolAction {
        let (key, salt) = (key_of(&address(u)), [self.now, lamports, u64::from(address(u)[0]), 9]);
        let account = n.head().unwrap().ledger.get(&key).unwrap().as_vk().unwrap();
        let exits = vec![Crossing::value(key_of(&to), lamports)];
        let claim = Claim::Leg {
            tx: tx_of(&salt, &exits, std::iter::once(key)),
            key,
            commitment: PLAIN,
            moves: Moves::lamports(-(lamports as i64)),
            before: PLAIN,
            vk: vk_of(&VkDesc::Signer(address(u))),
            nonce: account.nonce + later,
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
            fee: 0,
            auth_hex: hex::encode(u.sign(&wide(&claim.digest(&n.env().inst).unwrap())).to_bytes()),
            signer_pubkey_hex: Some(hex::encode(address(u))),
        }
    }

    /// L1 with the purse and the stake of producer `i`.
    fn as_producer(&self, i: usize) -> &InMemoryLiteSvmL1 {
        &self.purses[i]
    }

    /// The table of stakes as L1 has it now.
    fn table(&self) -> StakeTable {
        let v = self.l1.observe_vault().unwrap();
        let t = table_of(&v.stakers);
        assert_eq!((wide(&t.root())[..32].to_vec(), t.total()), (v.table_root.to_vec(), v.staked));
        t
    }
}

/// The statement that `msg` has a signature of by `key`, signed by it for another state.
fn second_statement(key: &SigningKey, msg: &WireMsg) -> Option<WireMsg> {
    use dsig_solana_wire::{finality::certified, keccak::HostKeccak256};
    let WireMsg::SignedStatement { signed_hex } = msg else { return None };
    let mut s = solana_squared_node::core::Signed::from_bytes(&hex::decode(signed_hex).unwrap()).filter(|s| s.staker == address(key))?;
    s.named.header = [0x66; 32];
    s.named.statement.digest = certified(&HostKeccak256, &s.named.block, &s.named.header);
    s.signature = key.sign(&s.named.statement.to_bytes()).to_bytes();
    Some(WireMsg::SignedStatement { signed_hex: hex::encode(s.to_bytes()) })
}

/// Every slot was won by who made its block, and the headers are one chain.
fn check_chain(s: &Sim) {
    let mut slot = 0;
    for b in s.blocks() {
        assert!(b.slot() > slot, "a block after one of a later slot");
        slot = b.slot();
        assert_eq!(s.proposed[&slot][&b.producer].batch, b.batch);
        assert!(s.locked.get(&b.seq).is_none_or(|l| *l == b.batch));
    }
    // The locks are one after another, each from where the last one ends.
    let mut next = 0;
    for (from, l) in &s.locks {
        assert_eq!(*from, next);
        next = l.0 + 1;
    }
    assert!(s.blocks().len() as u64 <= next);
}

/// Among all the chains that a member has heard of it votes for a block of the one that the rule takes (Lean `one_by_one_is_canonical`, `canonicalTip_congr`): so says every prevote for `number`
/// of a member that knew no quorum's. The chains are whole ones: of two blocks of one number the worse may have another after it, and that chain is longer (`canonicalTip_longest`).
fn votes_go_to_the_best_chain(s: &Sim, number: u64) {
    for v in s.picks.iter().filter(|v| v.number == number) {
        let of = |r: &Root| v.heard.get(r).map(|r| &s.heard[&v.member][r]);
        // From a block down to the one of `number`, as far as the member has them.
        let line = |r: &Root| std::iter::successors(of(r), |b| of(&b.parent).filter(|_| b.seq > number)).map(|b| (b.header.root(), b.seq, b.parent)).collect::<Vec<_>>();
        let start = |r: &Root| line(r).last().filter(|b| b.1 == number).map(|b| b.2);
        let from = start(&v.block).expect("a vote for a block whose chain did not reach the member");
        let tips: Vec<Tip> = v.heard.iter().filter(|r| start(r) == Some(from)).map(|r| Tip::from(&of(r).unwrap().header)).collect();
        let best = canonical_tip(&SSQ, tips.iter().map(|t| t.summary.global_slot).max().unwrap(), &tips).unwrap();
        let chain = line(&best.hash);
        assert!(chain.iter().any(|b| b.0 == v.block), "member {} voted for {:?} at {number}, and the best chain it had heard of is {chain:?}", v.member, v.block);
    }
}

/// The members that voted, with no quorum's prevotes known to them, for a block that the first lock from `number` on is of, when all of `blocks` had reached them.
fn voters_that_heard(s: &Sim, number: u64, blocks: &[&Block]) -> BTreeSet<u32> {
    let locked: BTreeSet<Root> = s.blocks()[number as usize..=s.locks[&number].0 as usize].iter().map(|b| b.header.root()).collect();
    let all = |v: &&Pick| v.number == number && locked.contains(&v.block) && blocks.iter().all(|b| v.heard.contains(&b.header.root()));
    s.picks.iter().filter(all).map(|v| v.member).collect()
}

/// The best of `blocks` by themselves.
fn best_of(blocks: &[&Block]) -> Root {
    let tips: Vec<Tip> = blocks.iter().map(|b| Tip::from(&b.header)).collect();
    canonical_tip(&SSQ, tips.iter().map(|t| t.summary.global_slot).max().unwrap(), &tips).unwrap().hash
}

/// Two producers win slots after one parent, and the one with the worse block wins another before it hears of the better block. All three blocks come to the members at once: they follow the chain of two.
#[test]
fn a_second_block_on_the_worse_of_two_winners_takes_the_number() {
    let mut s = Sim::new();
    s.until("batches", 60_000, |s| s.settled() >= 2);
    s.keep = true;
    let two = |s: &Sim| {
        let n = s.blocks().len() as u64;
        let level = s.agree() && (0..5).all(|i| s.producer(i).chain().unwrap().next_seq() == n);
        let by: Vec<PeerId> = s.held.iter().filter(|h| level && h.1 == n).map(|h| h.0).collect();
        (by.len() > 1).then(|| (n, [by[0], by[1]]))
    };
    s.until("two winners for one number", 400_000, |s| two(s).is_some());
    let (n, by) = two(&s).unwrap();
    s.silent = by.into();
    by.into_iter().for_each(|p| s.give(p));
    s.until("their blocks", 1_000, |s| by.iter().all(|p| s.made(*p, n).is_some()));
    let first = by.map(|p| s.made(p, n).unwrap());
    let best = best_of(&[&first[0], &first[1]]);
    let worse = usize::from(first[0].header.root() == best);
    // A producer looks two slots back for one it won, so none of these is passed over.
    for _ in 0..2_000 {
        if s.made(by[worse], n + 1).is_some() {
            break;
        }
        let now = s.producer(0).chain().unwrap().slot(s.l1.observe_vault().unwrap().slot).unwrap();
        s.jump(now + 3);
        s.run(TICK);
        s.give(by[worse]);
    }
    let second = s.made(by[worse], n + 1).expect("another slot for the producer of the worse block");
    assert_eq!(second.parent, first[worse].header.root());
    assert!(s.picks.iter().all(|v| v.number != n), "a vote before any block was out");
    s.silent.clear();
    for (from, to, msg) in std::mem::take(&mut s.letters) {
        s.send(from, to, msg);
    }
    s.until("a lock", 60_000, |s| s.blocks().len() as u64 > n && s.agree());
    let all = [&first[0], &first[1], &second];
    votes_go_to_the_best_chain(&s, n);
    assert!(voters_that_heard(&s, n, &all).len() >= 3, "a quorum has three members at least");
    assert_eq!((best_of(&all), s.blocks()[n as usize].header.root()), (second.header.root(), first[worse].header.root()));
    assert_eq!(s.locks[&n].0, n + 1, "one lock is of both");
    // The others that won meanwhile go on.
    s.keep = false;
    s.held.iter().map(|h| h.0).collect::<BTreeSet<_>>().into_iter().for_each(|p| s.give(p));
    s.until("them on L1", 120_000, |s| s.settled() > n + 1 && s.agree());
    check_chain(&s);
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")));
}

#[test]
fn five_producers_make_one_chain() {
    let start = Instant::now();
    // Twenty-four seats for these stakes, of which seventeen open an order: enough for the compact mode.
    let mut s = Sim::seated(96, None, 25);
    assert_eq!(s.manifest.slot_keys.as_ref().map(|k| (k.seating.seats.clone(), k.seating.threshold)), Some((vec![10, 6, 5, 2, 1], 17)));
    let step = |what: &str, s: &Sim| {
        println!("{:>6.1?} {:>7} ms: {what}; batch {}, {} on L1, slot {}", start.elapsed(), s.now, s.blocks().len(), s.settled(), s.blocks().last().map_or(0, Block::slot))
    };
    let makers = |b: &[Block]| b.iter().map(|b| b.producer).collect::<BTreeSet<_>>().len();

    // Several producers make the first batches, and L1 settles them.
    s.until("batches of three producers", 200_000, |s| makers(s.blocks()) >= 3 && s.settled() >= 4);
    let u: Vec<SigningKey> = (0..USERS).map(user).collect();
    assert_eq!(s.lamports(&u[0]), 100 * SOL);
    let (won, blocks) = (s.proposed.len(), s.blocks().len());
    let slots = s.blocks().last().unwrap().slot();
    assert!((won as u64) < slots, "some slots have no winner");
    step(&format!("{won} of {slots} slots were won, by {} producers", makers(&s.blocks()[..blocks])), &s);
    // What the light client shows passes the wallet's own check, which goes by the stakes that the manifest's entry names.
    let id = s.ask(PeerId::LightClient(0), RpcRequest::GetDeskState);
    let package = hex::decode(s.replies[&id].as_ref().unwrap()["light"].as_str().unwrap()).unwrap();
    light::verify(&s.manifest.handoff().unwrap().to_bytes(), &package).unwrap();

    // An order sealed to the round and one that was spoiled, of payers who asked for nothing before, in one batch.
    orders_under_slot_encryption(&mut s, &u);
    step("an order was opened and a spoiled one paid for the key set", &s);

    // Two winners after one parent, whose blocks are out at the same time: the members, who heard both, follow one.
    // Where a third was out before them its batch may be locked, or one of them is for the next round: then once more.
    let n = (0..5).find_map(|_| {
        s.hold = true;
        s.together.clear();
        s.until("two winners for one number", 200_000, |s| !s.hold);
        let n = s.blocks().len() as u64;
        s.until("their batch", 60_000, |s| s.blocks().len() as u64 > n && s.agree());
        (s.together.contains(&s.blocks()[n as usize].slot())).then_some(n)
    });
    let n = n.expect("a batch of one of the two");
    let first: Vec<&Block> = s.proposed.values().flat_map(|p| p.values()).filter(|b| b.seq == n && s.together.contains(&b.slot())).collect();
    assert!(first.len() > 1);
    // All that have heard both take one chain. It has the better of the two, unless one of the producers has already gone on from its own.
    let b = &s.blocks()[n as usize];
    votes_go_to_the_best_chain(&s, n);
    assert!(voters_that_heard(&s, n, &first).len() >= 3, "a quorum has three members at least");
    println!("  batch {n}: slots {:?} were won, and producer {} has the batch", first.iter().map(|b| (b.slot(), who(&s, &b.producer))).collect::<Vec<_>>(), who(&s, &b.producer));
    check_chain(&s);
    step("two winners made one chain", &s);

    // One producer goes down and another is cut off, with 300 of the 1,000 staked. The others go on, and nobody loses a bond for it.
    let bond = |s: &Sim| { let v = s.l1.observe_vault().unwrap(); v.staked + v.unbonding };
    let (was, from) = (bond(&s), s.blocks().len());
    s.nodes.insert(PeerId::Producer(1), None);
    s.apart.insert(PeerId::Producer(4));
    s.nodes.insert(PeerId::Committee(2), None);
    s.until("five more batches without two of the producers", 120_000, |s| s.blocks().len() >= from + 5 && s.settled() as usize >= from + 3);
    let away: Vec<_> = [1, 4].map(|i| key(&s, i)).into();
    assert!(s.blocks()[from + 1..].iter().all(|b| !away.contains(&b.producer)));
    s.run(5_000);
    assert_eq!(bond(&s), was, "an honest producer that was away lost a bond");
    let slashes: Vec<_> = s.acts.iter().filter(|a| a.1.starts_with("Slash")).collect();
    assert!(slashes.is_empty(), "{slashes:?}");
    step("two of five were away", &s);
    s.apart.clear();
    s.up(PeerId::Producer(1));
    s.up(PeerId::Committee(2));
    s.until("the two are back at the same state", 60_000, Sim::agree);
    step("they are back", &s);

    // A producer goes down when the members have locked its batch, before it is proved. The others have what it takes, and see to it.
    let n = s.blocks().len();
    s.until("a batch of a producer other than the operator", 120_000, |s| s.blocks().iter().skip(n).any(|b| b.producer != key(s, 0)));
    let b = s.blocks()[n..].iter().find(|b| b.producer != key(&s, 0)).unwrap().clone();
    let maker = PeerId::Producer(who(&s, &b.producer) as u32);
    assert!(s.settled() <= b.seq, "it is not settled yet");
    s.nodes.insert(maker, None);
    s.until("its batch on L1 without it", 60_000, |s| s.settled() > b.seq);
    s.up(maker);
    s.until("one chain again", 60_000, Sim::agree);
    step(&format!("{maker:?} went down with batch {} locked, and it settled", b.seq), &s);

    epochs(&mut s, &step);
    check_chain(&s);

    // Another history from the start, signed by producers whose keys somebody has.
    let tip = s.blocks().last().unwrap().header.root();
    let fork = forged(&s, 1, |slot| slot % 2 == 0, 100);
    let blocks_hex: Vec<String> = fork.iter().map(|b| hex::encode(b.to_bytes())).collect();
    for p in s.nodes.keys().copied().collect::<Vec<_>>() {
        s.feed(p, NodeIn::Net { from: PeerId::Producer(1), msg: WireMsg::ChainBlocks { blocks_hex: blocks_hex.clone(), locks_hex: vec![], begins: false } });
    }
    assert!(s.live().filter(|n| !matches!(n.0, PeerId::Prover(_))).all(|n| n.1.chain().unwrap().blocks().iter().any(|b| b.header.root() == tip)));
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")));
    let (n, total): (u32, Duration) = (s.slot_proofs.len() as u32, s.slot_proofs.iter().map(|p| p.0).sum());
    println!("{n} proofs of slots: {:.0?} each, {} bytes the largest", total / n, s.slot_proofs.iter().map(|p| p.1).max().unwrap());
    step("done", &s);
}

fn key(s: &Sim, i: usize) -> [u8; 32] {
    s.manifest.producers.as_ref().unwrap().keys().unwrap()[i]
}

fn who(s: &Sim, k: &[u8; 32]) -> usize {
    s.manifest.producers.as_ref().unwrap().keys().unwrap().iter().position(|p| p == k).unwrap()
}

fn orders_under_slot_encryption(s: &mut Sim, u: &[SigningKey]) {
    let sender = SlotSender::new(&s.manifest).unwrap();
    let (home, sent) = ([0x77; 32], 2_000_000);
    s.l1.airdrop(&home, 10_000_000).unwrap();
    let mut tries = 0;
    let (was, lane_seq, tickets, fees) = loop {
        tries += 1;
        assert!(tries < 5, "no round took the orders");
        s.until("an open round", 60_000, |s| s.agree() && !s.producer(2).status()["slot_orders"].is_null());
        let was: Vec<u64> = u.iter().map(|u| s.lamports(u)).collect();
        let status = s.producer(2).status();
        let id = s.ask(PeerId::Producer(2), RpcRequest::GetSlotColumns);
        let columns = s.replies[&id].clone().unwrap();
        let p = |k: &str| status["prices"][k].as_u64().unwrap();
        let asks = Asks { bits: transfer_bits(1, 1), tip: 10, prices: Prices { byte: p("byte"), bit: p("bit"), margin: p("margin") } };
        let slot = s.producer(2).head().unwrap().ledger.slot + 1;
        let inst = s.producer(2).env().inst;
        let order = |s: &mut Sim, n: usize, spoil: bool| {
            let by = Payer { key: &u[n], account: key_of(&address(&u[n])), commitment: PLAIN, nonce: s.account(&u[n]).nonce, slot };
            let hidden = s.pay(&u[n], home, sent, 1);
            let (lane, ticket, mut ct) = sender.seal(&columns, &address(&u[n]), &blind_payload(&hidden)).unwrap();
            if spoil {
                ct[1_000] ^= 4;
            } else {
                // The first member is told once that this order is void, with the keys that show the other one is.
                s.frames = Some(ticket);
            }
            let bytes = ct.len();
            let o = sender.order(&inst, &by, &asks, (lane, ticket, ct)).unwrap();
            let mut w = BinWriter::new();
            write_sealed_order(&mut w, &o);
            let a = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) };
            // To two different producers: neither knows who makes the batch.
            (s.ask(PeerId::Producer(2 + n as u32), RpcRequest::SubmitAction { action: a }), lane.seq, ticket, bytes)
        };
        let (good, bad) = (order(s, 0, false), order(s, 1, true));
        println!("{:>7}  orders of {} bytes for batch {}, with a plaintext of {}", s.now, good.3, good.1, blind_payload(&s.pay(&u[0], home, sent, 1)).len());
        // Compact mode has one ciphertext, ten bytes per allocated seat, the tag and the binding.
        let seats = s.manifest.slot_keys.as_ref().unwrap().seating.seats.iter().sum::<u32>() as usize;
        assert_eq!(good.3, 5 * 256 * 14 / 8 + seats * 10 + 16 + 32 + blind_payload(&s.pay(&u[0], home, sent, 1)).len());
        s.until("an answer to both", 60_000, |s| s.replies.contains_key(&good.0) && s.replies.contains_key(&bad.0));
        if s.replies[&good.0].is_ok() && s.replies[&bad.0].is_ok() && s.tickets(good.1).len() == 2 {
            let set = status["slot_orders"]["key_set_bytes"].as_u64().unwrap();
            let prices = &asks.prices;
            let fees = slot_fees(prices, set, good.3, asks.bits, asks.tip).unwrap();
            let data = (good.3 as u64 + 256) * prices.byte;
            let trace = (asks.bits * prices.bit).div_ceil(1_000_000);
            assert!(trace > 0);
            let margin = ((data + trace) * prices.margin).div_ceil(10_000);
            assert_eq!(fees[0], data + trace + margin + asks.tip);
            assert_eq!(fees[1] - fees[0], set * prices.byte);
            break (was, good.1, [good.2, bad.2], fees);
        }
        println!("  that round was not theirs: {:?} {:?}", s.replies[&good.0].as_ref().err(), s.replies[&bad.0].as_ref().err());
    };
    let mut want = tickets.to_vec();
    want.sort_unstable();
    assert_eq!(s.tickets(lane_seq), want);
    // A member signs, for the locked batch, a key that is not its seat's. Whoever has the batch says so, and its own keys were said nothing of.
    assert!(s.alerts.iter().all(|a| a.1 != "committee_bad_release"));
    let (b, seat) = (s.body(lane_seq).blind, s.manifest.slot_keys.as_ref().unwrap().seating.of(1).start);
    let member = load_ed25519_signing_key(s.made.keys_dir.join("committee-1.ed25519.key")).unwrap();
    let bad = Given::sign(&member, &b, 1, None, Some(encode_slot_keys(&vec![(b.pair, Release { member: seat as usize, bytes: vec![0x44; 640] })])), None);
    let answer = |g: &Given| WireMsg::TicketReleaseReply {
        member: g.member, seq: lane_seq, round: b.lane.round, release_wire_hex: None, slot_key_hex: g.slot_keys.as_ref().map(hex::encode), signature_hex: Some(hex::encode(g.signature)),
        flow_share_hex: None, flow_proof_hex: None, tickets_hex: None, seal_vote_hex: None,
    };
    // Nobody's word but its own: the same keys under another's signature are refused and say nothing of the member.
    let forged = Given { signature: Given::sign(&user(0), &b, 1, None, bad.slot_keys.clone(), None).signature, ..bad.clone() };
    for (g, convicted) in [(&forged, false), (&bad, true)] {
        for p in 0..5 {
            s.feed(PeerId::Producer(p), NodeIn::Net { from: PeerId::Committee(1), msg: answer(g) });
        }
        assert_eq!(s.alerts.iter().any(|a| a.1 == "committee_bad_release"), convicted);
    }
    s.until("the batch on L1", 60_000, |s| s.settled() > lane_seq && s.agree());
    // The part that called the good order void was refused by the member it was shown to, which then signed for the batch's own part.
    assert!(s.frames.is_none(), "no part was framed");
    assert!(s.refused.iter().any(|r| r.0 == PeerId::Committee(0) && r.1.contains("FalseVoid")), "{:?}", s.refused);
    let [fee, void] = fees;
    assert_eq!(was[0] - s.lamports(&u[0]), fee + sent, "the honest payer pays the fee and what its order sends");
    assert_eq!(was[1] - s.lamports(&u[1]), void, "the spoiler pays the fee and one key set, and its order does nothing");
    println!("  fee {fee}, with the key set {void}; batch {lane_seq}");
}

/// Over three epochs: a seed stands still from two thirds of the epoch before, and a stake draws two epochs after L1 has it.
fn epochs(s: &mut Sim, step: &dyn Fn(&str, &Sim)) {
    let (epoch, cutoff) = (SSQ.slots_per_epoch, SSQ.seed_cutoff);
    s.jump(cutoff + 5);
    let late = |s: &Sim| s.blocks().iter().filter(|b| b.header.summary.global_slot >= cutoff).count();
    s.until("blocks after the cutoff", 120_000, |s| late(s) >= 3 && s.agree());
    let (early, late): (Vec<_>, Vec<_>) = s.blocks().iter().map(|b| b.header.summary).partition(|h| h.global_slot < cutoff);
    let gathered = early.last().unwrap().next_seed_eta;
    assert!(late.iter().all(|h| (h.epoch, h.next_seed_eta) == (0, gathered)), "a draw after the cutoff moved the next seed");
    // Before epoch 1 begins, producers 0 and 1 take their stakes out of L1's table, and producer 4 doubles its own. Epoch 1 is drawn as before, and epoch 2 with that.
    let first = s.table();
    for i in [0, 1] {
        s.as_producer(i).unstake(STAKES[i] * BOND).unwrap();
    }
    let vrf = first.iter().nth(4).unwrap().1.0;
    s.as_producer(4).stake(STAKES[4] * BOND, &vrf).unwrap();
    // And somebody stakes whom the manifest does not name. The nodes find them on L1. What they win stays empty.
    let stranger = user(40);
    s.l1.rpc.give_dregg(&s.manifest, &address(&stranger), 90 * BOND).unwrap();
    s.l1.airdrop(&address(&stranger), SOL).unwrap();
    let key = solana_keypair::Keypair::new_from_array(stranger.to_bytes());
    InMemoryLiteSvmL1::new(s.l1.rpc.clone(), &s.manifest, None, Some(Arc::new(key))).unwrap().stake(90 * BOND, &vrf_secret(&stranger).public().0).unwrap();
    let later = s.table();
    assert_eq!((first.total(), later.total()), (STAKES.iter().sum::<u64>() * BOND, (STAKES[2] + STAKES[3] + 2 * STAKES[4] + 90) * BOND));
    for (e, table) in [(1, &first), (2, &later)] {
        s.jump(e * epoch + 3);
        // The locked chain is behind: blocks from before the epoch are locked in it too.
        let of = |s: &Sim| s.blocks().iter().filter(|b| b.header.summary.epoch == e).count();
        s.until("blocks of the next epoch", 120_000, |s| of(s) >= 4 && s.agree());
        let of: Vec<&Block> = s.blocks().iter().filter(|b| b.header.summary.epoch == e).collect();
        assert!(of.iter().all(|b| b.header.summary.staking_root == table.commitment()), "epoch {e} is drawn with another table");
        assert!(of.iter().all(|b| table.get(who(s, &b.producer) as u32).is_some()), "somebody without a stake won in epoch {e}");
        if e == 1 {
            assert!(of.iter().all(|b| b.header.summary.seed_eta == gathered), "the seed that was gathered in epoch 0");
        }
        let batches = of.len();
        // Those of epoch 2 are certified without the two that left, of whose stake the first block of the epoch still needed a quorum.
        let n = s.blocks().len() as u64;
        s.until("the epoch's blocks to be final", 60_000, |s| s.producer(0).last_certified().unwrap().number >= n);
        step(&format!("epoch {e}: {batches} batches, all final"), s);
    }
    // The stake moves again. Who starts from the manifest then has never seen the table of epoch 2, and nobody else need have: the stakers' accounts say what it was.
    s.as_producer(4).unstake(BOND).unwrap();
    let seen = s.l1.observe_vault().unwrap();
    assert!(s.table() != later && seen.tables.iter().any(|t| t.root == later.root()));
    let (dir, handoff) = (tempfile::tempdir().unwrap(), s.manifest.handoff().unwrap());
    let observes = |name: &str, seen: &L1VaultSnapshot| {
        let mut c = solana_squared_node::core::Chain::open(s.manifest.producers.as_ref().unwrap(), (handoff.instance, handoff.epoch), s.manifest.bin_profile(), dir.path().join(name)).unwrap();
        c.observe(seen).unwrap()
    };
    assert_eq!(observes("by the accounts", &seen), None);
    assert_eq!(observes("without them", &L1VaultSnapshot { stood: vec![], ..seen }), Some(later.root()));
}

/// Five producers with the devnet's shares go over two turns of the stakes' epoch. Before the first, one takes its stake out and another doubles its own; and a third is down, its seat as well, from before the
/// first turn until after the second. The blocks go on at each turn, by the stakes that L1 had an epoch before, in one history that settles; and who was away comes back to it, is drawn again and has lost nothing.
#[test]
fn the_stakes_turn_while_a_producer_is_away() {
    let stakes = [300, 250, 200, 150, 100];
    let mut s = Sim::staked(&stakes, 96, None, 5);
    s.until("batches", 200_000, |s| s.settled() >= 3 && s.agree());
    let first = s.table();
    let vrf = first.iter().nth(1).unwrap().1.0;
    let more = key(&s, 1);
    s.l1.rpc.give_dregg(&s.manifest, &more, stakes[1] * BOND).unwrap();
    s.as_producer(1).stake(stakes[1] * BOND, &vrf).unwrap();
    s.as_producer(3).unstake(stakes[3] * BOND).unwrap();
    let later = s.table();
    assert_eq!((first.total(), later.total()), (1_000 * BOND, 1_100 * BOND));
    let bonds = |s: &Sim| { let v = s.l1.observe_vault().unwrap(); (v.staked, v.unbonding, v.stakers.iter().map(|x| x.bonded).collect::<Vec<_>>()) };
    let had = bonds(&s);

    let away = [PeerId::Producer(4), PeerId::Committee(4)];
    away.into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    let of = |s: &Sim, e: u64| s.blocks().iter().filter(|b| b.header.summary.epoch == e).cloned().collect::<Vec<Block>>();
    for (e, table) in [(1, &first), (2, &later)] {
        let from = s.blocks().len() as u64;
        s.jump(e * SSQ.slots_per_epoch + 3);
        s.until("blocks of the next epoch", 200_000, |s| of(s, e).len() >= 4 && s.agree());
        let made = of(&s, e);
        assert!(made.iter().all(|b| b.header.summary.staking_root == table.commitment()), "epoch {e} is drawn with another table");
        assert!(made.iter().all(|b| b.producer != key(&s, 4) && table.get(who(&s, &b.producer) as u32).is_some()), "somebody who is away, or has no stake, won in epoch {e}");
        // No number is left out at the turn, and what was made after it is final and on L1.
        assert!(s.blocks().iter().zip(0..).all(|(b, n)| b.seq == n));
        s.until("the epoch's blocks to settle", 200_000, |s| s.settled() >= from + 4);
        println!("epoch {e}: {} batches by producers {:?}, {} on L1", made.len(), made.iter().map(|b| who(&s, &b.producer)).collect::<BTreeSet<_>>(), s.settled());
    }

    // It has seen neither turn: L1 says what the stakes were, and the others have the blocks.
    away.into_iter().for_each(|p| s.up(p));
    s.until("one history again", 120_000, Sim::agree);
    let back = s.blocks().len();
    s.until("a batch of the one that was away", 900_000, |s| s.blocks()[back..].iter().any(|b| b.producer == key(s, 4)));
    // Everybody starts again from the disk, in the second epoch after the one that they began in.
    let all: Vec<PeerId> = s.nodes.keys().copied().collect();
    all.iter().for_each(|p| drop(s.nodes.insert(*p, None)));
    s.run(1_000);
    all.into_iter().for_each(|p| s.up(p));
    let n = s.settled();
    s.until("more batches", 200_000, |s| s.settled() >= n + 2 && s.agree());
    assert!(of(&s, 2).iter().all(|b| b.producer != key(&s, 3) && b.header.summary.staking_root == later.commitment()));
    check_chain(&s);
    assert_eq!(bonds(&s), had, "somebody lost a bond over the turn");
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")), "{:?}", s.acts);
}

/// A chain from the start whose blocks are at the slots that `at` takes, signed with the key of producer `by`. Nobody won its slots.
fn forged(s: &Sim, by: usize, at: impl Fn(u64) -> bool, n: usize) -> Vec<Block> {
    let name = if by == 0 { "operator.key".into() } else { format!("producer-{by}.key") };
    let key = load_ed25519_signing_key(s.made.keys_dir.join(name)).unwrap();
    let _ = vrf_secret(&key);
    let dir = tempfile::tempdir().unwrap();
    let mut c = solana_squared_node::core::Chain::open(s.manifest.producers.as_ref().unwrap(), (s.manifest.handoff().unwrap().instance, s.manifest.handoff().unwrap().epoch), s.manifest.bin_profile(), dir.path().into()).unwrap();
    c.set_clock(0, 1);
    for slot in (1..).filter(|t| at(*t)).take(n) {
        let b = c.unproved(&key, slot, [slot, 1, 2, 3], None).unwrap();
        c.told(&b, slot).unwrap();
    }
    c.blocks().to_vec()
}

/// Somebody has the keys of producers that left, and signs another history from the start: hardly a block while they had little stake, and then one in
/// every other slot, until it is longer than the honest chain. Whoever knows neither takes the honest one: the longest gap is what counts.
#[test]
fn a_longer_chain_that_was_sparse_is_not_taken() {
    use solana_squared_node::core::{Chain, ProducerEntry, ProducersConfig, Verdict, vrf_pubkey_hex};
    let keys: Vec<SigningKey> = (1..=3).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
    let entry = |k: &SigningKey, stake| ProducerEntry { ed25519_pubkey_hex: hex::encode(address(k)), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(k)), stake, endpoint: String::new() };
    let of = ProducersConfig { seed_hex: "05".repeat(32), list: vec![entry(&keys[0], 80), entry(&keys[1], 15), entry(&keys[2], 5)] };
    let dir = tempfile::tempdir().unwrap();
    let open = |name: &str| {
        let mut c = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
        c.set_clock(0, 1);
        c.stakes_at(1, of.stakes().unwrap());
        c
    };
    // Epoch 1, some windows after the grace.
    let (window, now) = (10 * SSQ.sub_window_slots, SSQ.slots_per_epoch + 12 * SSQ.sub_window_slots);
    let make = |name: &str, by: &SigningKey, every: &dyn Fn(u64) -> u64| {
        let (mut c, mut slot) = (open(name), 0);
        loop {
            slot += every(slot);
            if slot > now {
                return c;
            }
            let b = c.unproved(by, slot, [slot, 9, 9, 9], None).unwrap();
            c.told(&b, slot).unwrap();
        }
    };
    let ours = make("honest", &keys[0], &|_| 2_000);
    let old = make("old keys", &keys[2], &|slot| if slot < 5 * window { 8_000 } else { 500 });
    let dense = make("dense", &keys[2], &|_| 1_000);
    let (a, b) = (ours.tip().summary, old.tip().summary);
    println!("honest: {} blocks, density {}; old keys: {} blocks, density {}", a.chain_length, a.density_at(&SSQ, now), b.chain_length, b.density_at(&SSQ, now));
    assert!(b.chain_length > a.chain_length && b.density_at(&SSQ, now) < a.density_at(&SSQ, now));

    // A node that has the honest chain by hearsay, and saw no lock.
    let mut node = open("node");
    assert_eq!(tell(&mut node, ours.blocks(), now), Ok(Verdict::Taken));
    assert_eq!(tell(&mut node, old.blocks(), now), Ok(Verdict::Worse));
    assert_eq!(node.tip().root(), ours.tip().root());
    // Of one that is denser as well it takes no block, since nobody shows that its slots were won.
    assert_eq!(node.consider(&dense.blocks()[0], now), Err("a block without its proof".into()));
    assert_eq!(node.tip().root(), ours.tip().root());
    // The other way round, whoever was told the old keys' chain first gives it up for the honest one.
    let mut misled = open("misled");
    tell(&mut misled, old.blocks(), now).unwrap();
    assert_eq!(misled.tip().root(), old.tip().root());
    assert_eq!(tell(&mut misled, ours.blocks(), now), Ok(Verdict::Taken));
    assert_eq!(misled.tip().root(), ours.tip().root());
    // Whoever saw the committee's locks does not weigh at all.
    let mut there = make("there", &keys[0], &|_| 2_000);
    there.lock_all();
    let e = tell(&mut there, dense.blocks(), now).unwrap_err();
    assert!(e.contains("against the lock"), "{e}");
    // One that began at a later block has nothing to say of what was before it, and no chain that parts there takes it back.
    let mut late = open("late");
    let from = 300;
    late.told_from(ours.blocks()[from].clone());
    assert_eq!(late.voting(), None, "where the votes are it learns from the next lock");
    assert_eq!(late.told(&ours.blocks()[3], now), Ok(Verdict::Known));
    assert!(tell(&mut late, dense.blocks(), now).is_err());
    assert_eq!(tell(&mut late, &dense.blocks()[..from], now), Ok(Verdict::Known));
    assert_eq!(late.told(&ours.blocks()[from + 1], now), Ok(Verdict::Taken));
    late.certify(3, ours.signed_digest(&ours.blocks()[3])).unwrap();
    assert_eq!((late.next_seq(), late.tip().root()), (from as u64 + 2, ours.blocks()[from + 1].header.root()));
}

/// Tell `c` of blocks one after another: what came of the last.
fn tell(c: &mut solana_squared_node::core::Chain, blocks: &[Block], now: u64) -> Result<solana_squared_node::core::Verdict, String> {
    blocks.iter().map(|b| c.told(b, now)).last().expect("a block").and_then(|v| blocks.iter().map(|b| c.told(b, now)).find(Result::is_err).unwrap_or(Ok(v)))
}

/// The honest chain had an outage once: twelve sub-windows without a block, so its minimum window density is 0 for ever. Much later somebody with old
/// keys leaves it, makes hardly a block for a while and then one in every 500 slots, until their chain is longer. By the summaries the two tie at 0
/// and the longer one wins. By the blocks in the window after the fork the honest chain wins: what both chains have before the fork costs neither.
#[test]
fn an_old_outage_does_not_give_the_chain_to_a_later_fork() {
    use panzk_zkvm::solana_squared::samasika::{Tip, better_chain, better_with, short_range};
    use solana_squared_node::core::{Chain, ProducerEntry, ProducersConfig, Verdict, vrf_pubkey_hex};
    let keys: Vec<SigningKey> = (1..=3).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
    let entry = |k: &SigningKey, stake| ProducerEntry { ed25519_pubkey_hex: hex::encode(address(k)), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(k)), stake, endpoint: String::new() };
    let of = ProducersConfig { seed_hex: "05".repeat(32), list: vec![entry(&keys[0], 80), entry(&keys[1], 15), entry(&keys[2], 5)] };
    let dir = tempfile::tempdir().unwrap();
    let open = |name: &str| {
        let mut c = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
        c.set_clock(0, 1);
        c.stakes_at(1, of.stakes().unwrap());
        c
    };
    let (sub, now) = (SSQ.sub_window_slots, SSQ.slots_per_epoch + 12 * SSQ.sub_window_slots);
    // `c` with a block of `by` at every `every`-th slot from `from` up to `to`.
    let grow = |c: &mut Chain, by: &SigningKey, from: u64, to: u64, every: u64| {
        for slot in (from..to).step_by(every as usize) {
            let b = c.unproved(by, slot, [slot, 9, 9, 9], None).unwrap();
            c.told(&b, slot).unwrap();
        }
    };
    // The outage is sub-windows 21 to 32. The fork leaves at sub-window 34.
    let mut shared = open("shared");
    grow(&mut shared, &keys[0], 2_000, 21 * sub, 2_000);
    grow(&mut shared, &keys[0], 33 * sub, 34 * sub, 2_000);
    let from = |name: &str| {
        let mut c = open(name);
        tell(&mut c, shared.blocks(), now).unwrap();
        c
    };
    let mut ours = from("honest");
    grow(&mut ours, &keys[0], 34 * sub, now, 2_000);
    let mut fork = from("old keys");
    grow(&mut fork, &keys[2], 34 * sub + 1, 56 * sub, 8_000);
    grow(&mut fork, &keys[2], 56 * sub, now, 500);
    let (a, b) = (Tip::from(ours.tip()), Tip::from(fork.tip()));
    assert_eq!((a.summary.density_at(&SSQ, now), b.summary.density_at(&SSQ, now)), (0, 0));
    assert!(b.summary.chain_length > a.summary.chain_length && !short_range(&SSQ, now, &a, &b));
    assert!(better_chain(&SSQ, now, &b, &a), "from the summaries alone the fork is taken");

    // A node that has the honest chain by hearsay is told the fork: the headers of both show where they part, and it keeps its own.
    let mut node = open("node");
    tell(&mut node, ours.blocks(), now).unwrap();
    let parted = shared.blocks().len();
    let c = node.fork_cert(parted as u64, &fork.blocks()[parted..]).unwrap();
    let (start, end) = c.window(&SSQ, &a, &b);
    let (left, right) = c.counts(&SSQ, &a, &b);
    println!("fork in sub-window {}, compared on slots {start} to {end}: {left} blocks against {right}; {} and {} records after {} shared", c.fork_at(&SSQ, &a, &b), c.left.len(), c.right.len(), c.shared.len());
    assert!(c.check(&a, &b), "{:?} {:?} {:?}", c.shared, c.left.first(), c.right.first());
    assert_eq!((c.fork_at(&SSQ, &a, &b), start, end), (34, 40 * sub as u128, 55 * sub as u128));
    // The same from the chains' whole records, as a node that kept every header has them.
    let whole = |c: &Chain| {
        let mut at = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join("none")).unwrap().tip().clone();
        let mut records = vec![];
        for b in c.blocks() {
            if at.summary.passes(&SSQ, b.slot()) {
                records.push(at.summary.record(at.root()));
            }
            at = b.header;
        }
        records
    };
    let all = panzk_zkvm::solana_squared::samasika::ForkCert::between(&whole(&ours), &whole(&fork));
    assert!(all.check(&a, &b) && all.shared.len() > 2 && all.clone().short() == c.clone().short(), "from the headers at the fork, or from all of them: one short form");
    assert_eq!((all.fork_at(&SSQ, &a, &b), all.counts(&SSQ, &a, &b)), (34, (left, right)));
    let inside = |c: &Chain| c.blocks().iter().filter(|b| (start..end).contains(&(b.slot() as u128))).count() as u64;
    assert_eq!((left, right), (inside(&ours), inside(&fork)));
    assert!(left > right && better_with(&SSQ, now, &a, &b, &c) && !better_with(&SSQ, now, &b, &a, &c.swap()));
    assert_eq!(tell(&mut node, fork.blocks(), now), Ok(Verdict::Worse));
    assert_eq!(node.tip().root(), ours.tip().root());
    // The other way round, whoever was told the fork first gives it up for the honest chain.
    let mut misled = open("misled");
    tell(&mut misled, fork.blocks(), now).unwrap();
    assert_eq!(misled.tip().root(), fork.tip().root());
    assert_eq!(tell(&mut misled, ours.blocks(), now), Ok(Verdict::Taken));
    assert_eq!(misled.tip().root(), ours.tip().root());
}

/// Whoever has the certificate of a block, or its lock, takes no chain without it, however long and dense that one is. A node that has neither takes the same chain.
#[test]
fn a_better_chain_without_the_certified_block_is_not_taken() {
    use solana_squared_node::core::{Chain, ProducerEntry, ProducersConfig, Verdict, vrf_pubkey_hex};
    let keys: Vec<SigningKey> = (1..=2).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
    let entry = |k: &SigningKey, stake| ProducerEntry { ed25519_pubkey_hex: hex::encode(address(k)), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(k)), stake, endpoint: String::new() };
    let of = ProducersConfig { seed_hex: "05".repeat(32), list: vec![entry(&keys[0], 80), entry(&keys[1], 20)] };
    let dir = tempfile::tempdir().unwrap();
    let open = |name: &str| {
        let mut c = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
        c.set_clock(0, 1);
        c
    };
    let grow = |c: &mut Chain, by: &SigningKey, from: u64, every: u64, n: u64| {
        for slot in (0..n).map(|i| from + i * every) {
            let b = c.unproved(by, slot, [slot, 9, 9, 9], None).unwrap();
            c.told(&b, slot).unwrap();
        }
    };
    let (mut ours, mut fork) = (open("ours"), open("fork"));
    grow(&mut ours, &keys[0], 40, 40, 6);
    fork.told(&ours.blocks()[0], 400).unwrap();
    grow(&mut fork, &keys[1], 41, 1, 60);
    // With nothing final the longer one is taken.
    let mut c = open("without");
    tell(&mut c, ours.blocks(), 400).unwrap();
    assert_eq!((tell(&mut c, fork.blocks(), 400), c.tip().root()), (Ok(Verdict::Taken), fork.tip().root()));

    let refused = Err("a chain without a block that the stake certified".to_string());
    let third = ours.signed_digest(&ours.blocks()[2]);
    let mut c = open("with");
    tell(&mut c, ours.blocks(), 400).unwrap();
    c.certify(2, third).unwrap();
    assert_eq!((c.done(), c.told(&fork.blocks()[2], 400)), (3, refused.clone()));
    assert_eq!((c.voting(), c.floor()), (Some(0), 3), "a certificate says nothing of where the votes are");
    // The same by a lock that is not yet certified.
    let mut l = open("locked");
    tell(&mut l, &ours.blocks()[..3], 400).unwrap();
    l.lock_all();
    tell(&mut l, &ours.blocks()[3..], 400).unwrap();
    let e = tell(&mut l, fork.blocks(), 400).unwrap_err();
    assert!(e.contains("against the lock") && l.tip().root() == ours.tip().root() && l.done() == 0, "{e}");
    assert_eq!((l.voting(), l.floor()), (Some(3), 3));
    // One that goes on from the certified or locked block is as good as before.
    let mut later = open("later");
    tell(&mut later, &ours.blocks()[..3], 400).unwrap();
    grow(&mut later, &keys[1], 130, 1, 60);
    for c in [&mut c, &mut l] {
        assert_eq!((tell(c, later.blocks(), 400), c.tip().root()), (Ok(Verdict::Taken), later.tip().root()));
    }
    // A node that was on the fork and gets the certificate leaves it, and one that has no block yet does not take it.
    let mut misled = open("misled");
    tell(&mut misled, fork.blocks(), 400).unwrap();
    misled.certify(2, third).unwrap();
    assert_eq!(misled.next_seq(), 2);
    let mut new = open("new");
    new.certify(2, third).unwrap();
    assert_eq!(tell(&mut new, fork.blocks(), 400), refused);
    assert_eq!((tell(&mut new, ours.blocks(), 400), new.tip().root()), (Ok(Verdict::Taken), ours.tip().root()));
    assert_eq!(open("proofs").consider(&ours.blocks()[0], 400), Err("a block without its proof".into()));
    // It begins again at the certified block and at no other.
    assert_eq!(new.anchor(Block { proof: None, ..ours.blocks()[2].clone() }), Err("not a later block with its proof".into()));
}

/// What is final stays final when the certificate of it is long let go of, and prevotes of a later quorum let a node take what goes on from their block.
#[test]
fn what_a_node_holds_to_only_grows() {
    use panzk_zkvm::solana_squared::blind_seq::{Ballot, Certificate, Phase, Round, Seal};
    use solana_squared_node::core::{Chain, ProducerEntry, ProducersConfig, Verdict, vrf_pubkey_hex};
    let keys: Vec<SigningKey> = (1..=2).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
    let entry = |k: &SigningKey, stake| ProducerEntry { ed25519_pubkey_hex: hex::encode(address(k)), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(k)), stake, endpoint: String::new() };
    let of = ProducersConfig { seed_hex: "05".repeat(32), list: vec![entry(&keys[0], 80), entry(&keys[1], 20)] };
    let dir = tempfile::tempdir().unwrap();
    let open = |name: &str| {
        let mut c = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
        c.set_clock(0, 1);
        c
    };
    let grow = |c: &mut Chain, by: usize, slots: &[u64]| {
        for slot in slots {
            let b = c.unproved(&keys[by], *slot, [*slot, 9, 9, 9], None).unwrap();
            c.told(&b, *slot).unwrap();
        }
    };
    let (mut a, mut b) = (open("a"), open("b"));
    grow(&mut a, 0, &[40]);
    grow(&mut b, 1, &[41, 80, 120]);
    let mut c = open("c");
    tell(&mut c, a.blocks(), 400).unwrap();
    c.certify(0, a.signed_digest(&a.blocks()[0])).unwrap();
    // Certificates of blocks that are not here push the first one out.
    (1..=70u8).for_each(|n| c.certify(n.into(), [n; 32]).unwrap());
    assert_eq!((c.floor(), c.done()), (1, 71));
    assert!(tell(&mut c, b.blocks(), 400).is_err());
    assert_eq!(c.tip().root(), a.tip().root());

    // The prevotes of a quorum, which whoever calls this has checked.
    let polka = |round, b: &Block| Certificate { ballot: Ballot { lane: Round { instance: [7; 32], epoch: 0, seq: 0, round }, phase: Phase::Prevote, batch: b.batch }, votes: vec![], seal: Seal::Signed(vec![]) };
    let mut d = open("d");
    tell(&mut d, a.blocks(), 400).unwrap();
    assert_eq!(d.prefer(&polka(40, &a.blocks()[0])), Ok(true));
    // Longer, and without the block that somebody may be locked on.
    assert_eq!((tell(&mut d, b.blocks(), 400), d.tip().root()), (Ok(Verdict::Worse), a.tip().root()));
    assert_eq!(d.prefer(&polka(41, &b.blocks()[0])), Ok(true));
    assert_eq!((d.choose(400), d.tip().root()), (Ok(true), b.tip().root()));
    // Late prevotes of an earlier round change nothing.
    assert_eq!((d.prefer(&polka(40, &a.blocks()[0])), d.choose(400), d.tip().root()), (Ok(true), Ok(false), b.tip().root()));
}

/// Somebody asks every member for votes for blocks that go on from nothing they know, more than they keep. The network goes on.
#[test]
fn calls_for_blocks_that_nobody_knows_take_no_votes_from_others() {
    let mut s = Sim::new();
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let n = s.producer(0).chain().unwrap().voting().unwrap();
    s.until("a block to bend", 60_000, |s| !s.blocks().is_empty());
    let (block, now) = (s.producer(0).chain().unwrap().whole(&s.blocks()[0].header.root()).unwrap(), s.producer(0).chain().unwrap().slot(s.l1.observe_vault().unwrap().slot).unwrap());
    for i in 0..100u64 {
        let mut b = Block { parent: [i, 1, 2, 3], seq: n + 5, ..block.clone() };
        b.header.summary.global_slot = now;
        let ask = WireMsg::ProposeBlock { number: n, round: now, block_hex: hex::encode(b.to_bytes()), body: None, polka_hex: None, proof: None };
        (0..5).for_each(|m| s.feed(PeerId::Committee(m), NodeIn::Net { from: PeerId::Producer(1), msg: ask.clone() }));
    }
    s.until("more batches", 90_000, |s| s.settled() >= n + 3 && s.agree());
}

/// A quorum prevotes a block, and the producers tell nobody, so nobody precommits it. One of them makes the next block on it. A member is shown those prevotes and asked for both blocks, for the next one without any prevotes for that: it
/// votes for the first, in the later round, and not for the other, which goes on from what it holds for the sake of who may be locked (Lean `StakerProgram`, `Staker.call`). When the producers are heard again the number is locked.
#[test]
fn a_member_that_knows_a_quorums_prevotes_votes_for_no_block_on_top() {
    let mut s = Sim::new();
    s.until("batches", 60_000, |s| s.settled() >= 1);
    let n = std::cell::Cell::new(0);
    let prevoted = |s: &Sim| {
        s.cast.iter().any(|(number, all)| {
            let of = |b: &String| all.iter().filter(|v| !v.3 && v.4 == *b).map(|v| STAKES[v.1 as usize]).sum::<u64>();
            n.set(*number);
            !s.locks.contains_key(number) && all.iter().all(|v| !v.3) && all.iter().any(|v| 3 * of(&v.4) > 2 * STAKES.iter().sum::<u64>())
        })
    };
    s.until("a quorum's prevotes", 60_000, prevoted);
    let n = n.get();
    s.silent = (0..5).map(PeerId::Producer).collect();
    // The producer that gathered them, and the block it makes next.
    let next = |s: &Sim| {
        (0..5).find_map(|i| {
            let k = s.producer(i).chain().unwrap();
            let (p, b) = k.polka().filter(|p| p.0.ballot.lane.seq == n)?;
            let on = k.blocks().iter().find(|x| x.seq == b.seq + 1 && x.slot() > b.slot() + 1)?;
            Some((i, p.clone(), k.whole(&b.header.root())?.clone(), k.whole(&on.header.root())?.clone()))
        })
    };
    s.until("a block on it", 400_000, |s| next(s).is_some());
    let (from, polka, first, on) = next(&s).unwrap();
    assert!(!s.locks.contains_key(&n) && s.votes(n).iter().all(|v| !v.3), "nobody precommitted");
    let ask = |round, b: &Block, p: Option<String>| WireMsg::ProposeBlock { number: n, round, block_hex: hex::encode(b.to_bytes()), body: None, polka_hex: p, proof: None };
    let shown = hex::encode(solana_squared_node::wire::encode_blind_cert(&polka).unwrap());
    let member = PeerId::Committee(1);
    for m in [ask(on.slot() - 1, &first, Some(shown)), ask(on.slot(), &on, None)] {
        s.feed(member, NodeIn::Net { from: PeerId::Producer(from), msg: m });
    }
    s.run(3_000);
    let of = |b: &Block, round| s.votes(n).iter().any(|v| (v.1, v.2, v.3) == (1, round, false) && v.4 == hex::encode(&b.batch[..4]));
    assert!(of(&first, on.slot() - 1), "it votes for what was prevoted: {:?}", s.votes(n));
    assert!(!of(&on, on.slot()), "and for nothing on top: {:?}", s.votes(n));
    s.silent.clear();
    s.until("a lock", 120_000, |s| s.locks.contains_key(&n));
    s.until("it on L1", 120_000, |s| s.settled() > n + 1 && s.agree());
}

/// Nobody knows the state after a block that is not locked, so nothing with orders or actions stands on one. Whoever has the chain sees that, without the batch.
#[test]
fn a_block_with_orders_stands_on_a_locked_one() {
    use solana_squared_node::core::{Chain, ProducerEntry, ProducersConfig, Verdict, vrf_pubkey_hex};
    let key = SigningKey::from_bytes(&[1; 32]);
    let entry = ProducerEntry { ed25519_pubkey_hex: hex::encode(address(&key)), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(&key)), stake: 80, endpoint: String::new() };
    let of = ProducersConfig { seed_hex: "05".repeat(32), list: vec![entry] };
    let dir = tempfile::tempdir().unwrap();
    let mut c = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join("c")).unwrap();
    c.set_clock(0, 1);
    let next = |c: &Chain, slot: u64, full: Option<([u8; 50], u32)>| c.unproved(&key, slot, [slot, 9, 9, 9], full).unwrap();
    // The first may have something in it: nothing is before it.
    let first = next(&c, 40, Some(([1; 50], 1)));
    assert_eq!(c.told(&first, 400), Ok(Verdict::Taken));
    let (full, empty) = (next(&c, 80, Some(([2; 50], 2))), next(&c, 81, None));
    assert_eq!((c.told(&full, 400), c.next_seq()), (Ok(Verdict::Early), 1));
    // One that says that it is empty and turns the pair of keys is not empty.
    let turned = next(&c, 82, Some((empty.batch, 2)));
    assert_eq!(c.told(&turned, 400), Ok(Verdict::Early));
    assert_eq!((c.told(&empty, 400), c.empty_at(1).is_some(), c.empty_at(0).is_none()), (Ok(Verdict::Taken), true, true));
    let on_it = next(&c, 120, Some(([3; 50], 2)));
    assert_eq!(c.told(&on_it, 400), Ok(Verdict::Early));
    // Once the one before is locked it is good.
    c.lock_all();
    assert_eq!((c.told(&on_it, 400), c.next_seq()), (Ok(Verdict::Taken), 3));
    // A node that has to check the batch first holds no chain with it before it has.
    let mut v = Chain::open(&of, ([7; 32], 0), dsig_binfield::BinZkProfile::Everyday80, dir.path().join("v")).unwrap();
    v.set_clock(0, 1);
    v.checks = true;
    assert_eq!((v.told(&first, 400), v.told(&empty, 400), v.next_seq()), (Ok(Verdict::Worse), Ok(Verdict::Worse), 0));
    assert_eq!(v.doubts().len(), 1);
    v.vouch(&first.header.root());
    assert_eq!((v.choose(400), v.next_seq()), (Ok(true), 2));
}

/// The stakers sign each block that is locked, and more than two thirds of the stake make it final. With 400 of 1,000 away nothing more is final, the chain goes on and nobody
/// loses anything. When that staker is back it signs what it missed, block after block.
#[test]
fn the_stake_certifies_blocks() {
    let mut s = Sim::new();
    let done = |s: &Sim| s.producer(1).last_certified().unwrap().number;
    s.until("final blocks", 60_000, |s| done(s) >= 3);
    // Two that have 300 together are not missed: 700 of 1,000 is a quorum.
    [1, 4].map(PeerId::Producer).into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    let last = |s: &Sim| s.producer(2).last_certified().unwrap().number;
    let n = last(&s);
    s.until("more of them without two stakers", 120_000, |s| last(s) >= n + 3);
    [1, 4].map(PeerId::Producer).into_iter().for_each(|p| s.up(p));
    s.until("everybody at one certificate", 60_000, |s| s.agree() && one_statement(s));
    check_statements(&s);

    let bond = |s: &Sim| { let v = s.l1.observe_vault().unwrap(); (v.staked, v.unbonding, v.stakers.iter().map(|x| x.bonded).collect::<Vec<_>>()) };
    let was = bond(&s);
    s.nodes.insert(PeerId::Producer(0), None);
    s.run(3_000);
    let (n, blocks) = (done(&s), s.producer(1).chain().unwrap().locked());
    s.until("five blocks more", 120_000, |s| s.producer(1).chain().unwrap().locked() >= blocks + 5);
    assert_eq!(done(&s), n, "600 of 1,000 are no quorum");
    s.run(20_000);
    assert_eq!(s.settled(), n, "L1 settles what is certified and nothing else");
    assert_eq!(bond(&s), was, "a staker that was away lost something");
    // With its member of the committee away too no batch is locked: the four others have 600 together. Nobody loses anything for that either.
    s.nodes.insert(PeerId::Committee(0), None);
    s.run(2_000);
    let locked = s.producer(1).chain().unwrap().locked();
    s.run(15_000);
    assert_eq!(s.producer(1).chain().unwrap().locked(), locked, "four of five members are no quorum with less than two thirds of the stake");
    assert_eq!(bond(&s), was);
    s.up(PeerId::Committee(0));
    s.until("a batch by the quorum that is back", 60_000, |s| s.producer(1).chain().unwrap().locked() > locked);
    // Those that go down in the meantime have what they signed on their disks.
    s.nodes.insert(PeerId::Producer(2), None);
    s.up(PeerId::Producer(2));
    s.up(PeerId::Producer(0));
    let to = s.producer(1).chain().unwrap().locked();
    s.until("the blocks of the meantime to be final", 60_000, |s| done(s) >= to && one_statement(s));
    check_statements(&s);
    s.until("them on L1", 60_000, |s| s.settled() >= to);
    // L1 has the chain of statements that the nodes have.
    let l1 = s.l1.observe_vault().unwrap().certified.unwrap().statement().unwrap();
    assert!(l1.number >= to && s.producer(3).certificate(l1.number).unwrap().named.statement == l1);
    println!("final up to block {to}; {n} before the largest staker went away and {} after it was back", done(&s));
    assert!(s.alerts.is_empty() && s.acts.iter().all(|a| !a.1.starts_with("Slash")), "{:?}", s.alerts);
}

/// `max_seqs` is how many batches a committee that hands over has keys for. Producers have no such committee, and their chain goes on past it and settles.
#[test]
fn the_chain_goes_on_past_the_numbers_of_an_epoch() {
    let mut s = Sim::of(2);
    s.until("batches past the second", 200_000, |s| s.settled() >= 5 && s.agree());
    check_chain(&s);
    assert!(s.alerts.is_empty(), "{:?}", s.alerts);
}

/// A quorum is away while many slots are won, and whoever has seen the blocks goes down and comes back, one after another and then all at once. The chain is on their disks, and the quorum that is
/// back locks all of it.
#[test]
fn a_long_time_without_a_quorum_uses_up_no_number() {
    let mut s = Sim::with(96, None);
    // At a time when nothing is voted on: a block that the quorum prevoted before it went away is locked first, by itself.
    s.until("batches", 60_000, |s| s.settled() >= 2 && (0..5).all(|i| unlocked(s, i).is_empty()));
    [PeerId::Producer(0), PeerId::Committee(0)].into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    s.run(3_000);
    let of = |s: &Sim, i: u32| { let k = s.producer(i).chain().unwrap(); (k.locked(), k.next_seq()) };
    let (n, _) = of(&s, 1);
    // One in 67 slots is won by the 600 that are there.
    s.run(200_000);
    let (locked, tip) = of(&s, 1);
    println!("{} blocks after the last lock in 2,000 slots", tip - locked);
    assert!(locked == n && (15..50).contains(&(tip - n)));
    // Those that made blocks go down, one after another, and come back.
    for i in 1..5 {
        s.nodes.insert(PeerId::Producer(i), None);
        s.run(1_000);
        s.up(PeerId::Producer(i));
        s.run(6_000);
    }
    assert!(of(&s, 1).1 >= tip);
    // Then all of them at once.
    let all: Vec<PeerId> = s.nodes.keys().copied().collect();
    all.iter().for_each(|p| drop(s.nodes.insert(*p, None)));
    s.run(1_000);
    all.into_iter().for_each(|p| s.up(p));
    assert!(of(&s, 1).1 >= tip, "the chain is on the disk");
    let back = s.now;
    s.until("the number to be locked", 60_000, |s| of(s, 1).0 > tip.max(n));
    println!("locked {} ms after the quorum was back: {:?}", s.now - back, s.locks[&n]);
    assert!(s.locks[&n].0 >= tip - 1, "one lock is of all that grew");
    s.until("more batches", 200_000, |s| s.settled() >= tip + 2 && s.agree());
    check_chain(&s);
}

/// Exactly 25 seats. First split the network into two minorities across an epoch boundary.
/// Then leave exactly a quorum online, and finally restart it from disk in the next epoch.
#[test]
fn twenty_five_seats_recover_across_epochs() {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { drawn: Some([0x25; 32]), ..options(&[7, 6, 5, 4, 3], 96, 25, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    let seating = &s.manifest.slot_keys.as_ref().unwrap().seating;
    assert_eq!((&seating.seats[..], seating.threshold), (&[7, 6, 5, 4, 3][..], 17));
    let stake = s.table();
    assert_eq!(stake.total(), 25 * BOND);
    let caught_up = |s: &Sim| s.agree() && s.settled() == s.blocks().len() as u64;
    // Start each partition between votes, with no uncommitted tip left to lock.
    let quiet = |s: &Sim| caught_up(s) && (0..5).all(|i| s.producer(i).chain().unwrap().next_seq() == s.settled());
    s.until("initial settlement", 120_000, |s| s.settled() >= 2 && quiet(s));
    let before = s.settled();
    let prefix: Vec<_> = s.blocks().iter().map(|b| b.header.root()).collect();

    // Both sides see L1, each side can produce, neither can certify.
    for i in [0, 2] {
        s.split.extend([PeerId::Committee(i), PeerId::Producer(i)]);
    }
    s.jump(SSQ.slots_per_epoch + 3);
    let split_at = s.now;
    // An odd cut truncates a frame, an even cut leaves a zero-filled tail.
    // Keep the 16-byte header in both logs and interrupt the body.
    for (p, down, cut) in [(PeerId::Committee(1), 1_000, 17), (PeerId::Producer(2), 1_500, 18)] {
        s.falls(p, false, down);
        scenario::tear(s.dir.path().join(format!("{p:?}")), |n| (cut - 1) % n);
    }
    s.until("both partitions grew", 180_000, |s| {
        s.now >= split_at + 1_500 && [0, 1].iter().all(|&i| s.producer(i).chain().unwrap().tip().summary.epoch == 1)
    });
    assert_ne!(s.producer(0).chain().unwrap().tip().root(), s.producer(1).chain().unwrap().tip().root());
    let hold = |s: &mut Sim, from: u64| {
        s.run(2 * ROUND_TIMEOUT_MS + 2 * L1_SLOT);
        assert_eq!(s.settled(), from);
        assert!((0..5).all(|i| s.producer(i).chain().unwrap().locked() == from));
    };
    hold(&mut s, before);
    s.split.clear();
    s.until("settlement after the split", 180_000, |s| s.settled() > before && quiet(s));
    assert_eq!(s.blocks()[..prefix.len()].iter().map(|b| b.header.root()).collect::<Vec<_>>(), prefix);
    check_chain(&s);

    // First 7 + 5 + 4, then 7 + 6 + 4. Only the second group can certify.
    let from = s.settled();
    let isolate = |s: &mut Sim, i| {
        s.apart = [i, 4].into_iter().flat_map(|j| [PeerId::Committee(j), PeerId::Producer(j)]).collect();
    };
    isolate(&mut s, 1);
    s.jump(2 * SSQ.slots_per_epoch + 3);
    s.until("sixteen seats grow a tip", 180_000, |s| s.producer(0).chain().unwrap().tip().summary.epoch == 2);
    hold(&mut s, from);
    isolate(&mut s, 2);
    s.until("seventeen seats settle in epoch two", 180_000, |s| {
        s.settled() >= from + 2 && s.blocks().get((s.settled() - 1) as usize).is_some_and(|b| b.header.summary.epoch == 2)
    });
    s.apart.clear();
    s.until("all seats caught up", 180_000, caught_up);
    let settled = s.settled();
    let peers: Vec<_> = s.nodes.keys().copied().collect();
    for p in peers {
        s.falls(p, true, 500);
    }
    s.run(1_000);
    assert!(s.nodes.values().all(Option::is_some));
    s.until("progress after the cold restart", 180_000, |s| s.settled() > settled && caught_up(s));
    orders_under_slot_encryption(&mut s, &[user(0), user(1)]);
    s.until("the order and the same state on L1", 120_000, caught_up);
    let v = s.l1.observe_vault().unwrap();
    assert_eq!(s.producer(0).head().unwrap().ledger.commitment()[..], v.state[..]);
    assert_eq!((v.staked, v.unbonding, v.frozen), (stake.total(), 0, false));
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")));
    assert!(s.blocks().iter().all(|b| b.header.summary.staking_root == stake.commitment()));
    check_chain(&s);
    println!("25 seats, three epochs, settled {before} then {from} then {settled} and {} after restart", v.seq);
}

/// The staker of 400 goes away for more than an epoch. The chain grows without it and nothing is final. When it is back one lock takes in all that grew, the stakers sign the statement of each block in turn,
/// by the tables of three epochs, and L1 takes them one after another.
#[test]
fn the_chain_grows_for_an_epoch_without_a_quorum() {
    let mut s = Sim::proving(96);
    // At a time when nothing is voted on: a block that the quorum prevoted before it went away is locked first, by itself. And when all that is locked has settled: a batch whose header the quorum has
    // not signed by then waits for it.
    s.until("batches", 120_000, |s| s.settled() >= 3 && (0..5).all(|i| unlocked(s, i).is_empty()) && s.settled() == s.producer(1).chain().unwrap().locked());
    let bond = |s: &Sim| { let v = s.l1.observe_vault().unwrap(); (v.staked, v.unbonding, v.stakers.iter().map(|x| x.bonded).collect::<Vec<_>>()) };
    let was = bond(&s);
    [PeerId::Producer(0), PeerId::Committee(0)].into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    // What was on its way comes to an end.
    s.run(5_000);
    let chain = |s: &Sim| { let k = s.producer(1).chain().unwrap(); (k.locked(), k.next_seq(), k.tip().summary) };
    let (from, _, before) = chain(&s);
    // The last lock before it left may have no certificate.
    let fin = s.producer(1).last_certified().unwrap().number;
    s.until("what is certified to settle", 60_000, |s| s.settled() >= fin);
    let left = s.now;
    for e in [0, 1, 2] {
        if e > 0 {
            s.jump(e * SSQ.slots_per_epoch + 3);
        }
        s.run(70_000);
        let (locked, tip, t) = chain(&s);
        println!("epoch {e}: {} blocks after the last lock, length {}, density {}; {} on L1", tip - locked, t.chain_length, t.min_window_density, s.settled());
        assert!(locked == from && t.epoch == e && tip >= from + 4 * (e + 1), "the chain stands still at {tip}");
    }
    let (_, tip, after) = chain(&s);
    assert!(after.chain_length > before.chain_length + 12);
    // Every node that is there has it, and nothing more is final.
    s.until("one tip", 20_000, |s| s.live().filter_map(|n| n.1.chain()).filter(|k| k.next_seq() > from).map(|k| k.tip().root()).collect::<BTreeSet<_>>().len() == 1);
    assert_eq!((s.settled(), s.producer(1).last_certified().unwrap().number), (fin, fin));
    assert_eq!(bond(&s), was, "a staker that was away lost something");
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")), "{:?}", s.acts);

    // Somebody puts a batch with something in it on the tip. No node takes it, and no member votes for it.
    let by = load_ed25519_signing_key(s.made.keys_dir.join("producer-1.key")).unwrap();
    let now = s.producer(1).chain().unwrap().slot(s.l1.observe_vault().unwrap().slot).unwrap();
    let full = s.producer(1).chain().unwrap().unproved(&by, now, [1; 4], Some(([0x77; 50], 0))).unwrap();
    let ask = WireMsg::ProposeBlock { number: from, round: now, block_hex: hex::encode(full.to_bytes()), body: None, polka_hex: None, proof: None };
    s.nodes.keys().copied().collect::<Vec<_>>().into_iter().for_each(|p| s.feed(p, NodeIn::Net { from: PeerId::Producer(1), msg: ask.clone() }));
    s.run(3_000);
    assert!(s.live().filter_map(|n| n.1.chain()).all(|k| !k.has(&full.header.root())));
    assert!(s.votes(from).iter().all(|v| v.4 != "77777777"));

    s.up(PeerId::Producer(0));
    s.up(PeerId::Committee(0));
    let back = s.now;
    s.until("a lock", 60_000, |s| s.locks.contains_key(&from));
    let (to, _, by, at) = s.locks[&from].clone();
    println!("away for {} s of the test and {} slots; the first lock {} ms after the return, by {by:?}: numbers {from} to {to}", (back - left) / 1_000, after.global_slot - before.global_slot, at - back);
    assert!(to + 1 >= tip, "one lock is of all that grew");
    s.until("every block of the span to be certified", 120_000, |s| s.producer(1).last_certified().unwrap().number > to);
    println!("all {} certified {} ms after the return", to + 1 - from, s.now - back);
    s.until("them on L1", 300_000, |s| s.settled() > to && s.agree() && one_statement(s));
    println!("all {} on L1 {} ms after the return", to + 1 - from, s.now - back);
    // Each block has a certificate. A single proof can settle several consecutive batches.
    let certified = s.acts.iter().filter(|a| a.1 == "Certify" && a.2.is_ok()).count() as u64;
    assert!(certified > to, "{certified} certificates through batch {to}");
    assert!((0..=to).all(|i| s.proved.contains(&i)), "proofs through batch {to}: {:?}", s.proved);
    let k = s.producer(1).chain().unwrap();
    assert!((from + 1..=to).all(|n| k.empty_at(n).is_some()), "all but the first are empty");
    assert_eq!(bond(&s), was);
    check_statements(&s);
    check_chain(&s);
    // And it goes on with what is sent.
    let n = s.settled();
    s.until("more batches", 90_000, |s| s.settled() >= n + 2);
}

/// The blocks of producer `i`'s chain that it has not seen locked.
fn unlocked(s: &Sim, i: u32) -> Vec<Block> {
    let k = s.producer(i).chain().unwrap();
    k.blocks()[(k.locked() - k.first()) as usize..].to_vec()
}

/// Whether member `m` has voted for `b`.
fn has_voted(s: &Sim, m: u32, b: &Block) -> bool {
    s.cast.values().flatten().any(|v| v.1 == m && v.4 == hex::encode(&b.batch[..4]))
}

/// The staker of 400 is back, and its producer asks for votes for the block it made before it left. The first lock is of the chain that the others have by now, all of it.
fn back_to_the_chain_that_grew(s: &mut Sim, number: u64) {
    let grown = unlocked(s, 1);
    assert!((2..5).all(|i| unlocked(s, i).last().map(|b| b.batch) == grown.last().map(|b| b.batch)), "one chain");
    s.up(PeerId::Producer(0));
    s.up(PeerId::Committee(0));
    let back = s.now;
    // The producers that stayed are heard a moment later than the members.
    s.split = (1..5).map(PeerId::Producer).collect();
    s.run(700);
    s.split.clear();
    s.until("a lock", 60_000, |s| s.locks.contains_key(&number));
    let (to, _, by, at) = s.locks[&number].clone();
    println!("{} blocks grew; the first lock {} ms after the return, by {by:?}: numbers {number} to {to}", grown.len(), at - back);
    s.until("one chain", 60_000, |s| s.agree());
    let now = s.producer(1).chain().unwrap();
    assert!(grown.iter().all(|b| now.holds(b.seq, &b.batch)), "what grew was put aside: {:?}", s.votes(number));
    assert!(to >= number + grown.len() as u64 - 1, "one lock is of all that grew: {:?}", s.votes(number));
    s.until("it on L1", 120_000, |s| s.settled() > to && s.agree());
    check_chain(s);
    assert!(s.alerts.is_empty() && s.acts.iter().all(|a| !a.1.starts_with("Slash")), "{:?}", s.alerts);
}

/// The largest staker makes a block and goes away before its member voted for it. The others vote for it, go on from it, and are no quorum. With the vote of that member they would be one for that
/// block alone.
#[test]
fn a_vote_from_before_an_outage_does_not_end_the_first_lock_early() {
    let mut s = Sim::new();
    s.until("batches", 60_000, |s| s.settled() >= 2);
    let own = |s: &Sim| {
        let k = s.producer(0).chain().unwrap();
        unlocked(s, 0).first().filter(|b| k.voting() == Some(b.seq) && b.producer == key(s, 0) && !has_voted(s, 0, b)).cloned()
    };
    s.until("a block of the largest staker", 120_000, |s| own(s).is_some());
    let first = own(&s).unwrap();
    [PeerId::Producer(0), PeerId::Committee(0)].into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    s.until("the votes of the others", 10_000, |s| (1..5).all(|m| has_voted(s, m, &first)));
    s.until("more blocks", 120_000, |s| unlocked(s, 1).len() >= 5);
    s.run(1_000);
    assert!(!has_voted(&s, 0, &first) && unlocked(&s, 1)[0].batch == first.batch, "the chain goes on from it");
    back_to_the_chain_that_grew(&mut s, first.seq);
}

/// The largest staker's producer makes a block that only two of the members see, and those vote for it. Then it is away, and all the others go on with another chain, those two as well. When it is back
/// with its member the two old votes and that member's are more than two thirds. The network does not go back to that block.
#[test]
fn votes_from_before_an_outage_do_not_put_aside_what_grew() {
    let mut s = Sim::new();
    s.until("batches", 60_000, |s| s.settled() >= 2 && (0..5).all(|i| unlocked(s, i).is_empty()));
    s.nodes.insert(PeerId::Committee(0), None);
    s.split = [PeerId::Producer(0), PeerId::Committee(1), PeerId::Committee(4)].into();
    s.until("a block of the largest staker", 120_000, |s| unlocked(s, 0).first().is_some_and(|b| has_voted(s, 1, b) && has_voted(s, 4, b)));
    let left = unlocked(&s, 0)[0].clone();
    s.nodes.insert(PeerId::Producer(0), None);
    // What it made after that one is as old.
    s.until("a longer chain", 400_000, |s| unlocked(s, 1).len() >= 12);
    s.split.clear();
    let on = |s: &Sim, m: u32| s.nodes[&PeerId::Committee(m)].as_ref().unwrap().chain().unwrap().holds(left.seq, &unlocked(s, 1)[0].batch);
    s.until("the two on it", 60_000, |s| on(s, 1) && on(s, 4));
    s.run(4_000);
    assert!(unlocked(&s, 1)[0].batch != left.batch);
    back_to_the_chain_that_grew(&mut s, left.seq);
}

/// While the quorum is away the others are cut in two, and each half makes a chain of its own. When all are back the lock is of one of the two, and every node is on it.
#[test]
fn a_fork_without_a_quorum_ends_with_the_lock() {
    let mut s = Sim::new();
    s.until("batches", 60_000, |s| s.settled() >= 2);
    [PeerId::Producer(0), PeerId::Committee(0)].into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    s.run(5_000);
    s.split = [PeerId::Producer(1), PeerId::Committee(1)].into();
    let from = s.producer(1).chain().unwrap().locked();
    let chain = |s: &Sim, i: u32| s.producer(i).chain().unwrap().blocks()[from as usize..].to_vec();
    let last = s.now + 60_000;
    s.until("both to have some blocks", 400_000, |s| s.now > last && chain(s, 1).len() >= 4 && chain(s, 2).len() >= 4);
    let (a, b) = (chain(&s, 1), chain(&s, 2));
    let shared = a.iter().zip(&b).take_while(|(a, b)| a.batch == b.batch).count();
    println!("two chains after number {from}: {} and {} blocks, {shared} of them shared", a.len(), b.len());
    assert!(a.len() > shared && b.len() > shared);
    s.split.clear();
    s.up(PeerId::Producer(0));
    s.up(PeerId::Committee(0));
    let back = s.now;
    let tip = a.len().max(b.len()) as u64;
    s.until("a lock of what grew", 90_000, |s| s.producer(1).chain().unwrap().locked() >= from + tip && s.agree());
    println!("one chain {} ms after the return; the first lock: {:?}", s.now - back, s.locks[&from]);
    let now = chain(&s, 1);
    let is = |x: &[Block]| x[shared..].iter().all(|b| now.iter().any(|n| n.batch == b.batch));
    assert!(is(&a) != is(&b), "one of the two and not the other");
    for (p, n) in s.live().filter(|n| !matches!(n.0, PeerId::Prover(_))) {
        assert_eq!(locked(n)[from as usize].batch, now[0].batch, "{p:?} is on another chain");
    }
    let to = from + tip;
    s.until("it on L1", 200_000, |s| s.settled() >= to && s.agree() && one_statement(s));
    check_chain(&s);
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")) && s.alerts.is_empty(), "{:?}", s.alerts);
}

/// All that are up and follow the chain have the same last certificate.
fn one_statement(s: &Sim) -> bool {
    let all: BTreeSet<Vec<u8>> = s.live().filter_map(|n| n.1.last_certified()).map(|f| f.to_bytes().to_vec()).collect();
    all.len() == 1
}

/// The last certified statement is the chain of all the blocks before it, made again from them and the headers on L1.
fn check_statements(s: &Sim) {
    let (k, last) = (s.producer(0).chain().unwrap(), s.producer(0).last_certified().unwrap());
    let b = &k.blocks()[last.number as usize - 1];
    assert_eq!((b.seq + 1, b.slot(), k.done()), (last.number, last.slot, last.number));
    for (p, n) in s.live().filter(|n| n.1.last_certified().is_some()) {
        let k = n.chain().unwrap();
        let of = |k: &solana_squared_node::core::Chain| k.block(b.seq).map(|b| k.signed_digest(b));
        assert!(of(k).is_none_or(|d| Some(d) == of(s.producer(0).chain().unwrap())), "{p:?} is on another chain");
    }
}

/// A staker that signs two statements of one number loses its stake by its two signatures, and so does whoever stands behind it. Nobody else loses anything, and the network
/// goes on.
#[test]
fn two_statements_of_one_number_cost_the_stake() {
    let mut s = Sim::with(96, Some((60, 3)));
    // Whoever staked behind it counts from the next epoch's table on, and the blocks of the epoch after that are certified by that one.
    for e in 1..=2 {
        let n = s.settled();
        s.until("final blocks", 60_000, |s| s.settled() >= n + 2);
        s.jump(e * SSQ.slots_per_epoch + 3);
    }
    // A statement is measured by the table of the block before it, so that one has to be of this epoch.
    s.until("blocks by the table that has both", 60_000, |s| s.producer(0).last_certified().unwrap().slot >= 2 * SSQ.slots_per_epoch);
    let weight = |s: &Sim, i: usize| { let v = s.l1.observe_vault().unwrap(); v.voters.iter().find(|x| x.key == key(s, i)).unwrap().weights.iter().find(|w| w.0 == 1).unwrap().1 };
    assert_eq!((weight(&s, 3), weight(&s, 2)), ((STAKES[3] + 60) * BOND, STAKES[2] * BOND));
    let its = load_ed25519_signing_key(s.made.keys_dir.join("producer-3.key")).unwrap();
    let stakes = |s: &Sim| s.l1.observe_vault().unwrap().stakers.into_iter().map(|x| (x.key, x.bonded)).collect::<BTreeMap<_, _>>();
    let mut before = stakes(&s);
    s.sign_twice = Some(its.clone());
    s.until("both stakes to be taken", 60_000, |s| stakes(s).len() < 5);
    assert!(s.alerts.iter().any(|a| a.1 == "two_statements"));
    assert_eq!((before.remove(&address(&its)), before.remove(&address(&user(50)))), (Some(STAKES[3] * BOND), Some(60 * BOND)));
    assert_eq!(stakes(&s), before, "nobody else's stake moves");
    s.sign_twice = None;
    // Its signature counts for nothing any more, and what stood behind it is out of what a quorum is measured against.
    let n = s.settled();
    s.until("more batches on L1", 90_000, |s| s.settled() >= n + 3 && s.agree());
}

/// Packets are lost, late and doubled, and producers and members go down at any moment and come back with their logs. No producer makes two blocks in a slot,
/// no number has two locks, and when the network is calm again everybody has one chain and one state.
#[test]
fn producers_that_crash_on_a_bad_network_make_one_chain() {
    let first: u64 = std::env::var("FIRST_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    std::thread::scope(|t| (first..first + 4).for_each(|n| drop(t.spawn(move || bad_network(n)))));
}

fn bad_network(seed: u64) {
    let mut s = Sim::new();
    (s.rng, s.lost, s.twice, s.jumps) = (seed * 7_919 + 3, 12, 10, Some(PeerId::Producer(1)));
    let (mut down, mut crashes) = (Vec::<(u64, PeerId)>::new(), 0);
    while s.now < 90_000 {
        s.run(300);
        for i in (0..down.len()).rev() {
            if down[i].0 <= s.now {
                let p = down.remove(i).1;
                s.up(p);
            }
        }
        // Two at once at most, and one member of the five. Without the one with 400 of the 1,000 there is no quorum for a while.
        if down.len() < 2 && s.below(100) < 25 {
            let p = if s.below(3) == 0 { PeerId::Committee(s.below(5) as u32) } else { PeerId::Producer(s.below(5) as u32) };
            let member = |p: &PeerId| matches!(p, PeerId::Committee(_));
            if s.nodes[&p].is_some() && !(member(&p) && down.iter().any(|d| member(&d.1))) {
                s.nodes.insert(p, None);
                down.push((s.now + 500 + s.below(6_000), p));
                crashes += 1;
            }
        }
    }
    (s.lost, s.twice) = (0, 0);
    down.into_iter().for_each(|d| s.up(d.1));
    let n = s.settled();
    s.until("one chain and state, and more batches", 90_000, |s| s.agree() && s.settled() >= n + 2);
    check_chain(&s);
    let long = s.locks.iter().map(|(from, l)| l.0 + 1 - from).max().unwrap_or(0);
    println!("seed {seed}: {crashes} crashes, {} batches, {} on L1, {} slots won, {long} blocks in the longest lock", s.blocks().len(), s.settled(), s.proposed.len());
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")) && n >= 5, "{n} batches settled");
}

/// A producer, a member and the light client are away for more batches than anybody keeps with their proofs. They begin again at a locked batch, and the
/// producer makes batches again.
#[test]
fn whoever_was_away_for_long_comes_back() {
    let mut s = Sim::of(160);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let gone = [PeerId::Producer(1), PeerId::Committee(3), PeerId::LightClient(0)];
    gone.iter().for_each(|p| drop(s.nodes.insert(*p, None)));
    let from = s.blocks().len();
    s.until("seventy batches", 900_000, |s| s.blocks().len() >= from + 70);
    gone.iter().for_each(|p| s.up(*p));
    s.until("one chain", 60_000, Sim::agree);
    // Also the certificates that it went past: whoever keeps every batch checks each by its own.
    let all = |n: &NodeCore| n.last_certified().is_none_or(|l| (1..=l.number).all(|k| n.certificate(k).is_some()));
    s.until("every certificate", 10_000, |s| s.live().filter(|n| !matches!(n.0, PeerId::Producer(_) | PeerId::Prover(_))).all(|n| all(n.1)));
    let n = s.producer(1).chain().unwrap().locked();
    let me = key(&s, 1);
    s.until("a batch of the one that was away", 200_000, |s| locked(s.producer(1)).iter().any(|b| b.seq >= n && b.producer == me));
    s.until("it on L1", 60_000, |s| s.settled() > n);
    // And it all starts again from the disk.
    for p in gone {
        s.nodes.insert(p, None);
        s.up(p);
    }
    s.until("one chain", 60_000, Sim::agree);
    println!("{} batches away, and back at {n}; {} on L1", 70, s.settled());
}

/// A producer that was away while twenty batches with something in them were locked takes them one after another: the next only when it has the batch and the lock of the one before. It asks for each a
/// few times and reads each a few times, however many messages come meanwhile: a batch may be megabytes, with a proof for each order in it.
#[test]
fn whoever_was_away_asks_for_each_batch_a_few_times() {
    let mut s = Sim::of(1_024);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let p = PeerId::Producer(4);
    let full = |n: &NodeCore, from: u64| {
        let k = n.chain().unwrap();
        (from..k.locked()).filter(|q| k.empty_at(*q).is_none()).count() as u64
    };
    let from = s.producer(4).chain().unwrap().locked();
    s.nodes.insert(p, None);
    while full(s.producer(0), from) < 20 {
        let n = full(s.producer(0), from);
        s.l1.deposit(SOL, &solana_key(&address(&user(0))), None).unwrap();
        s.until("one more batch with something in it", 400_000, |s| full(s.producer(0), from) > n);
    }
    s.questions.clear();
    s.up(p);
    let (begun, to) = (s.now, s.producer(0).chain().unwrap().locked());
    s.until("the producer to be level", 60_000, |s| s.producer(4).chain().unwrap().locked() >= to && s.producer(4).head().unwrap().seq >= to);
    let ([bodies, chain], read, n) = (s.questions[&p], s.producer(4).batches_read(), full(s.producer(0), from));
    println!("level after {} ms: {n} batches with something in them, asked for {bodies} times, and {chain} times for the chain; {read} read", s.now - begun);
    // Once each, a few that every producer is asked for together, and what a tick asks.
    assert!(bodies <= 3 * n && chain <= 6 * n && read <= 2 * n + 4, "{n} batches: {bodies} questions for them, {chain} for the chain, and {read} read");
}

/// Somebody has the members list a payment while the producers are down. When those are up none of them has the list, and their next block is without the payment. The members once refused such a block at
/// the vote, when it was in everybody's chain: four batches were locked, and none after them.
#[test]
fn a_list_that_no_producer_has_stops_nothing() {
    let mut s = Sim::proving(1_024);
    s.until("two batches", 60_000, |s| s.settled() >= 2);
    let makers: Vec<PeerId> = (0..STAKES.len() as u32).map(PeerId::Producer).collect();
    let pays = s.pay_by(s.producer(0), s.producer(0).head().unwrap().ledger.slot + 30, &user(0), [0x77; 32], SOL, 0);
    // The members hear of it, and of each other's lists, while the producers are down.
    makers.iter().for_each(|p| drop(s.nodes.insert(*p, None)));
    for i in 0..STAKES.len() as u32 {
        let id = s.ask(PeerId::Committee(i), RpcRequest::ListAction { action: pays.clone() });
        assert!(matches!(s.replies.get(&id), Some(Ok(_))), "{:?}", s.replies.get(&id));
    }
    s.run(10_000);
    makers.iter().for_each(|p| s.up(*p));
    let locked = |s: &Sim| s.producer(1).chain().map_or(0, |k| k.locked());
    s.run(5_000);
    let was = locked(&s);
    s.l1.deposit(SOL, &solana_key(&address(&user(1))), None).unwrap();
    s.run(120_000);
    assert!(locked(&s) > was + 3, "nothing is locked any more");
    assert!(s.proved.contains(&0), "no proof settled the first batch");
}

/// A producer whose disk is full signs no block, says why, and answers who waits for its block with the next: it makes blocks again when there is room.
#[test]
fn a_producer_whose_disk_is_full_signs_no_block_and_says_so() {
    let mut s = Sim::of(1_024);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let (p, me) = (PeerId::Producer(0), key(&s, 0));
    let made = |s: &Sim| s.proposed.values().filter(|b| b.contains_key(&me)).count();
    let disk = |s: &Sim| s.producer(0).status()["disk_error"].as_str().map(String::from);
    assert!(disk(&s).is_none());
    // Nothing can be written beside the slot that it signed last.
    let beside = s.dir.path().join(format!("{p:?}")).join("blocks/new-signed");
    std::fs::create_dir(&beside).unwrap();
    s.run(500);
    let before = made(&s);
    s.until("a slot that it wins and cannot write down", 400_000, |s| disk(s).is_some());
    s.run(5_000);
    assert_eq!(made(&s), before, "a block of a slot that its disk does not know of");
    std::fs::remove_dir(&beside).unwrap();
    s.until("a block of it", 400_000, |s| made(s) > before && disk(s).is_none());
    s.until("one chain", 100_000, Sim::agree);
    check_chain(&s);
}

/// Whoever was away asks one producer for the batches that it lacks. Whichever that is has them, whoever made them, and after it started again too.
#[test]
fn every_producer_has_the_batches_of_the_others() {
    let mut s = Sim::of(1_024);
    let makers = |s: &Sim| s.blocks().iter().take(s.settled() as usize).map(|b| b.producer).collect::<BTreeSet<_>>().len();
    s.until("batches of three producers on L1", 400_000, |s| makers(s) >= 3 && s.agree());
    let n = s.settled();
    // L1 may show the last batch as settled while what was published of it is still on its way to the others.
    s.run(100);
    for p in (0..STAKES.len() as u32).map(PeerId::Producer) {
        s.nodes.insert(p, None);
        s.up(p);
        let node = s.nodes.get_mut(&p).unwrap().as_mut().unwrap();
        let has = |seq: &u64| {
            let got = node.handle(NodeIn::Net { from: PeerId::Committee(0), msg: WireMsg::SampleDa { seq: *seq, include_full_data: true } }).unwrap();
            got.iter().any(|e| matches!(e, NodeEffect::Send { to: PeerId::Committee(0), msg: WireMsg::PublishDaStrip { seq: of, script_hex: Some(_), .. } } if of == seq))
        };
        let all: Vec<u64> = (0..n).filter(has).collect();
        assert_eq!(all, (0..n).collect::<Vec<_>>(), "{p:?} has not all of the {n} batches");
    }
}

/// A producer that signs two blocks for a slot it won loses its stake by its two signatures. The network goes on, with one chain,
/// though it had 400 of the 1,000: what a quorum is measured against is the stake that is left. The first evidence never reaches L1, and the watchtower goes down after it.
#[test]
fn two_blocks_for_one_slot_cost_the_stake() {
    let mut s = Sim::new();
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let before = s.l1.observe_vault().unwrap();
    let me = key(&s, 0);
    s.doubles = Some(load_ed25519_signing_key(s.made.keys_dir.join("operator.key")).unwrap());
    let has = |s: &Sim| s.l1.observe_vault().unwrap().stakers.iter().find(|x| x.key == me).map(|x| x.bonded);
    assert_eq!(has(&s), Some(STAKES[0] * BOND));
    s.evidence_lost = 1;
    s.until("evidence that is lost", 200_000, |s| s.evidence_lost == 0);
    s.doubles = None;
    s.nodes.insert(PeerId::Watchtower(0), None);
    s.up(PeerId::Watchtower(0));
    s.until("the stake to be taken", 200_000, |s| has(s).is_none());
    assert_eq!(s.l1.observe_vault().unwrap().staked, before.staked - STAKES[0] * BOND);
    assert!(s.alerts.iter().any(|a| a.1 == "two_blocks"));
    let n = s.settled();
    s.until("more batches and one chain", 60_000, |s| s.settled() >= n + 3 && s.agree());
    check_chain(&s);
}

/// Kept scenarios with private orders, where L1 settles by proofs in the room of every network that `keygen` makes: each member makes each batch again, and what it writes is what is proved. A storm of
/// fifteen batches takes two minutes, nearly all of it the proofs.
#[test]
fn kept_storms_that_settle_by_proofs() {
    use self::scenario::{self, Family};
    scenario::drive::<storm::Storm>(Family::Producers, scenario::proved(Family::Producers, &[1346684807463]));
}

/// The same storm where the producers have turns.
#[test]
fn a_kept_storm_that_settles_by_proofs_on_two_gears() {
    use scenario::Family;
    scenario::drive::<storm::Storm<true>>(Family::Producers, scenario::proved(Family::Producers, &[1346684807463]));
}
