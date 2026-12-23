// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network of five producers with unequal stakes: who wins a slot makes the batch, whoever is away owes nothing, two winners end in one chain,
//! and orders are sealed to a round of the whole committee with nothing asked for first.
//!
//! The nodes are [`NodeCore`]s with their logs on disk, the proofs of slots and of batches are proofs, and L1 is the vault's program in LiteSVM. Time and
//! the network are made here, as in `chaos_netsim`.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test --profile measure -p solana-squared-node --test samasika_consensus -- --nocapture

#![cfg(feature = "litesvm-backend")]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_solana_wire::ledger_run::Crossing;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;
use panzk_zkvm::solana_squared::economics::Prices;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::samasika::{SSQ, StakeTable};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Ledger, Moves, Root, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net, solana_key};
use serde_json::Value;
use solana_squared_node::book::{PublicPart, blind_payload, transfer_bits};
use solana_squared_node::cli::{GeneratedCluster, KeygenOptions, bootstrap_l1, generate_cluster_configs};
use solana_squared_node::config::{NetworkManifest, RoleConfig, load_ed25519_signing_key, load_solana_keypair};
use solana_squared_node::core::{Block, BroadcastTarget, NodeCore, NodeEffect, NodeIn, execute_prover_job, made_by, vrf_secret};
use solana_squared_node::l1::{InMemoryLiteSvmL1, L1Action, L1Adapter, table_of};
use panzk_zkvm::solana_squared::slot_encrypt::{Release, VoidProof};
use solana_squared_node::slots::{Asks, Given, Payer, SlotSender, decode_part, encode_part, encode_slot_keys, slot_fees};
use solana_squared_node::wire::{BinReader, BinWriter, encode_availability, encode_blind_batch, read_lane, MempoolAction, PeerId, ProverOutput, RpcRequest, RpcResponse, WireMsg, WsEvent, decode_blind_batch, write_sealed_order};

const TICK: u64 = 50;
/// Milliseconds of one of L1's slots, and L1's slots in one of the producers'. One in forty is won, so there is a batch every four seconds.
const L1_SLOT: u64 = 100;
const SLOT: u64 = 1;
/// In least bonds.
const STAKES: [u64; 5] = [400, 250, 200, 100, 50];
const BOND: u64 = 1_000_000_000_000;
const SOL: u64 = 1_000_000_000;
const PLAIN: Root = [7, 0, 0, 0];
const USERS: usize = 6;

fn user(n: usize) -> SigningKey {
    SigningKey::from_bytes(&[n as u8 + 0x40; 32])
}

fn address(k: &SigningKey) -> [u8; 32] {
    k.verifying_key().to_bytes()
}

enum Event {
    Packet { from: PeerId, to: PeerId, msg: WireMsg },
    Give(PeerId, NodeIn),
}

struct Sim {
    made: GeneratedCluster,
    manifest: NetworkManifest,
    dir: tempfile::TempDir,
    l1: InMemoryLiteSvmL1,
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
    /// By slot: who proposed what, and in which round, as it was first sent.
    proposed: BTreeMap<u64, BTreeMap<[u8; 32], (Block, u8)>>,
    rng: u64,
    /// Of a hundred packets, how many are lost, and how many come twice.
    lost: u64,
    twice: u64,
    /// A producer that sends each of its proposals for the last round as well, which would leave no round for anybody after it.
    jumps: Option<PeerId>,
    /// A producer that signs another block for each slot it wins.
    doubles: Option<SigningKey>,
    /// A staker that signs another statement for each number it signs, and sends that one to half of the others.
    sign_twice: Option<SigningKey>,
    /// By number: the locked batch's root, and its tickets.
    locked: BTreeMap<u64, ([u8; 50], Vec<u32>)>,
    /// The round of each lock, and the members in it; and every vote as it was first sent, by number: when, the member, the round, the phase and the batch.
    locks: BTreeMap<u64, (u8, Vec<u32>)>,
    cast: BTreeMap<u64, Vec<(u64, u32, u8, bool, String)>>,
    slot_proofs: Vec<(Duration, usize)>,
    /// The proofs of won slots are kept back until two producers have one for the same number, and then come at once.
    hold: bool,
    held: Vec<(PeerId, u64, NodeIn)>,
    /// The slots of those that came at once.
    together: BTreeSet<u64>,
    /// The ticket of an order under slot encryption that the first member is told is void, once, in place of what its batch's part says.
    frames: Option<u32>,
    /// What a node refused of a batch's part.
    refused: Vec<(PeerId, String)>,
    /// The locked batches that have orders under slot encryption.
    slotted: BTreeMap<u64, BlindBatch>,
}

impl Sim {
    fn new() -> Self {
        Self::of(96)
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
        let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").expect("SOLANA_SQUARED_SBF_SO names solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions {
            max_seqs, provers: 1, producers: STAKES.to_vec(), seats, slot_len: SLOT, wind_slots: 0, ..KeygenOptions::new(dir.path().join("net"))
        };
        let t = Instant::now();
        let made = generate_cluster_configs(&o).unwrap();
        println!("keys and configurations: {:.2?}", t.elapsed());
        let mut manifest = made.manifest.clone();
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
        let mut s = Sim {
            made, manifest, dir, l1, nodes: BTreeMap::new(), apart: BTreeSet::new(), queue: BTreeMap::new(), count: 0, now: 0, replies: BTreeMap::new(), asked: 0,
            alerts: vec![], acts: vec![], proposed: BTreeMap::new(), rng: 1, lost: 0, twice: 0, jumps: None, doubles: None, sign_twice: None, locked: BTreeMap::new(), locks: BTreeMap::new(), cast: BTreeMap::new(), slot_proofs: vec![], hold: false, held: vec![], together: BTreeSet::new(),
            frames: None, refused: vec![], slotted: BTreeMap::new(),
        };
        let t = Instant::now();
        let all = (0..5).map(PeerId::Committee).chain((0..5).map(PeerId::Producer)).chain([PeerId::Prover(0), PeerId::Watchtower(0), PeerId::LightClient(0)]);
        all.for_each(|p| s.up(p));
        println!("thirteen nodes: {:.2?}", t.elapsed());
        s
    }

    fn up(&mut self, p: PeerId) {
        let path = match p {
            PeerId::Producer(i) => &self.made.producers[i as usize],
            PeerId::Committee(i) => &self.made.committee[i as usize],
            PeerId::Prover(i) => &self.made.provers[i as usize],
            PeerId::Watchtower(_) => &self.made.watchtower,
            _ => &self.made.light_client,
        };
        let cfg = RoleConfig { wal_dir: self.dir.path().join(format!("{p:?}")), poll_interval_ms: TICK, round_timeout_ms: 1_200, ..RoleConfig::load(path).unwrap() };
        let node = NodeCore::open(&cfg, &self.manifest).unwrap_or_else(|e| panic!("{p:?} does not come up: {e}"));
        assert_eq!(node.peer_id, p);
        self.nodes.insert(p, Some(node));
        let l1 = self.l1.observe_vault().unwrap();
        self.feed(p, NodeIn::L1Observed(l1));
    }

    fn at(&mut self, when: u64, e: Event) {
        self.count += 1;
        self.queue.insert((when, self.count), e);
    }

    fn see(&mut self, msg: &WireMsg) {
        let raw = |s: &str| hex::decode(s).unwrap();
        match msg {
            WireMsg::ProposeBlind { block_hex: Some(b), lane_hex, .. } => {
                let (b, round) = (Block::from_bytes(&raw(b)).unwrap(), raw(lane_hex)[48]);
                let was = self.proposed.entry(b.slot()).or_default().entry(b.producer).or_insert_with(|| (b.clone(), round));
                assert_eq!(was.0.batch, b.batch, "a producer made two blocks in slot {}", b.slot());
            }
            WireMsg::LockedBatch { batch_wire_hex, .. } => {
                let b = decode_blind_batch(&raw(batch_wire_hex)).unwrap();
                let WireMsg::LockedBatch { lock_cert_hex, .. } = msg else { unreachable!() };
                let c = solana_squared_node::wire::decode_blind_cert(&raw(lock_cert_hex)).unwrap();
                let by = (c.ballot.lane.round, c.votes.iter().map(|v| v.0.member).collect::<Vec<_>>());
                let was = self.locked.insert(b.lane.seq, (b.root(), b.orders.iter().map(|o| o.ticket).collect()));
                if b.slotted().next().is_some() {
                    self.slotted.insert(b.lane.seq, b.clone());
                }
                assert!(was.as_ref().is_none_or(|w| w.0 == b.root()), "two locks at {}: the second of round {}, in {by:?}; the first {:?}; votes {:?}", b.lane.seq, b.lane.round, self.locks.get(&b.lane.seq), self.votes(b.lane.seq));
                self.locks.insert(b.lane.seq, by);
            }
            WireMsg::CastVote { vote_wire_hex } => {
                let v = solana_squared_node::wire::decode_vote(&raw(vote_wire_hex)).unwrap();
                let l = v.ballot.lane;
                let all = self.cast.entry(l.seq).or_default();
                let of = (v.signed.member, l.round, v.ballot.phase as u8 == 1, hex::encode(&v.ballot.batch[..4]));
                if all.iter().all(|a| (a.1, a.2, a.3, &a.4) != (of.0, of.1, of.2, &of.3)) {
                    all.push((self.now, of.0, of.1, of.2, of.3));
                }
            }
            _ => {}
        }
    }

    fn votes(&self, seq: u64) -> &[(u64, u32, u8, bool, String)] {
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
        sequencing.slot_part_hex = Some(hex::encode(encode_part(&part)));
        Some(framed)
    }

    fn send(&mut self, from: PeerId, to: PeerId, msg: WireMsg) {
        if self.apart.contains(&from) || self.apart.contains(&to) {
            return;
        }
        let framed = self.frames.filter(|_| to == PeerId::Committee(0)).and_then(|t| Self::framed(t, &msg));
        self.frames = self.frames.filter(|_| framed.is_none());
        let msg = framed.unwrap_or(msg);
        if self.below(100) < self.lost {
            return;
        }
        for _ in 0..1 + u64::from(self.below(100) < self.twice) {
            let when = self.now + 1 + self.below(20 + 4 * self.lost);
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
            NodeEffect::Send { to, msg } => {
                self.see(&msg);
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
                if let (true, WireMsg::ProposeBlind { lane_hex, batch_wire_hex, availability_wire_hex, block_hex, public_hex, .. }) = (self.jumps == Some(p), &msg) {
                    let last = WireMsg::ProposeBlind {
                        lane_hex: format!("{}{:02x}", &lane_hex[..96], self.manifest.max_rounds - 1),
                        batch_wire_hex: batch_wire_hex.clone(), availability_wire_hex: availability_wire_hex.clone(), valid_polka_hex: None,
                        block_hex: block_hex.clone(), public_hex: public_hex.clone(), earlier_hex: vec![],
                    };
                    to.iter().for_each(|q| self.send(p, *q, last.clone()));
                }
                let other = self.sign_twice.as_ref().and_then(|k| second_statement(k, &msg));
                other.into_iter().for_each(|m| to.iter().step_by(2).for_each(|q| self.send(p, *q, m.clone())));
                let rival = self.doubles.clone().and_then(|k| self.rival(p, &k, &msg));
                to.iter().for_each(|q| self.send(p, *q, msg.clone()));
                rival.into_iter().for_each(|m| to.iter().for_each(|q| self.send(p, *q, m.clone())));
            }
            NodeEffect::RpcReply { req_id, resp } => {
                let r = if let RpcResponse::Ok(v) = resp { Ok(v) } else if let RpcResponse::Err(e) = resp { Err(e) } else { unreachable!() };
                assert!(self.replies.insert(req_id, r).is_none(), "a request answered twice");
            }
            NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. }) => self.alerts.push((p, kind)),
            NodeEffect::WsBroadcast(_) => {}
            NodeEffect::RunProverJob(job) => {
                let output: ProverOutput = execute_prover_job(&job, self.manifest.bin_profile(), 0, false).unwrap();
                self.at(self.now + 200, Event::Give(p, NodeIn::ProverCompleted(output)));
            }
            NodeEffect::ProveSlot(m) => {
                let t = Instant::now();
                let proof = m.prove();
                self.slot_proofs.push((t.elapsed(), proof.as_ref().map_or(0, |p| p.proof.to_bytes().len())));
                let done = NodeIn::SlotProved { seq: m.seq, slot: m.slot(), proof };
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
                let r = self.l1.execute_action(&a);
                let name = format!("{a:?}").split([' ', '{', '(']).next().unwrap().to_string();
                if std::env::var_os("CHAOS_LOG").is_some() {
                    println!("{:>7} {p:?} {name}: {r:?}", self.now);
                }
                if !matches!(a, L1Action::Tidy) {
                    self.acts.push((p, name, r));
                }
                let seen = self.l1.observe_vault().unwrap();
                self.feed(p, NodeIn::L1Observed(seen));
            }
        }
    }

    /// Another batch for the slot of the proposal `msg` that `p` makes, with a block that `key` signs.
    fn rival(&self, p: PeerId, key: &SigningKey, msg: &WireMsg) -> Option<WireMsg> {
        let WireMsg::ProposeBlind { lane_hex, block_hex: Some(b), .. } = msg else { return None };
        let raw = |s: &str| hex::decode(s).unwrap();
        let first = Block::from_bytes(&raw(b)).unwrap();
        if first.producer != address(key) {
            return None;
        }
        let node = self.nodes[&p].as_ref()?;
        let head = node.head()?;
        let public = PublicPart { slot: first.slot(), inbox: head.ledger.inbox, deposits: vec![], items: vec![], prices: [9, 9, 9] }.to_bytes();
        let lane = read_lane(&mut BinReader::new(&raw(lane_hex))).unwrap();
        let WireMsg::ProposeBlind { batch_wire_hex, .. } = msg else { return None };
        let was = decode_blind_batch(&raw(batch_wire_hex)).unwrap();
        let digest = PublicPart::digest(&public);
        let (batch, a) = BlindBatch::new(lane, was.prev, was.pair, vec![], vec![], made_by(&digest, &first.producer, first.slot())).unwrap();
        let mut block = node.chain()?.unproved(key, first.slot(), first.header.summary.last_vrf_out, batch.root())?;
        (block.public, block.proof) = (digest, first.proof.clone());
        Some(WireMsg::ProposeBlind {
            lane_hex: lane_hex.clone(), batch_wire_hex: hex::encode(encode_blind_batch(&batch)), availability_wire_hex: hex::encode(encode_availability(&a)),
            valid_polka_hex: None, block_hex: Some(hex::encode(block.to_bytes())), public_hex: Some(hex::encode(&public)), earlier_hex: vec![],
        })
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
                    Event::Packet { from, to, msg } => self.feed(to, NodeIn::Net { from, msg }),
                    Event::Give(p, input) => self.feed(p, input),
                }
            }
            self.now = tick;
            if self.now % L1_SLOT == 0 {
                self.l1.warp_slots(1).unwrap();
            }
            let l1 = self.l1.observe_vault().unwrap();
            for p in self.nodes.keys().copied().collect::<Vec<_>>() {
                if self.now % L1_SLOT == 0 {
                    self.feed(p, NodeIn::L1Observed(l1.clone()));
                }
                self.feed(p, NodeIn::Tick { now_ms: self.now, l1_slot: l1.slot });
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
        self.producer(0).chain().unwrap().blocks()
    }

    fn settled(&self) -> u64 {
        self.l1.observe_vault().unwrap().seq
    }

    /// The producers' and members' chains and states are one, for all that are up and reached.
    fn agree(&self) -> bool {
        let roots: BTreeSet<Root> = self.live().filter(|n| !matches!(n.0, PeerId::Prover(_))).map(|n| n.1.chain().unwrap().tip().root()).collect();
        let states: BTreeSet<Vec<u8>> = self.live().filter_map(|n| n.1.head()).map(|h| h.ledger.commitment().to_vec()).collect();
        roots.len() == 1 && states.len() == 1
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
        let (key, salt, n) = (key_of(&address(u)), [self.now, lamports, u64::from(address(u)[0]), 9], self.producer(0));
        let exits = vec![Crossing::value(key_of(&to), lamports)];
        let claim = Claim::Leg {
            tx: tx_of(&salt, &exits, std::iter::once(key)),
            key,
            commitment: PLAIN,
            moves: Moves::lamports(-(lamports as i64)),
            before: PLAIN,
            vk: vk_of(&VkDesc::Signer(address(u))),
            nonce: self.account(u).nonce + later,
            slot: n.head().unwrap().ledger.slot + 1,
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
    fn as_producer(&self, i: usize) -> InMemoryLiteSvmL1 {
        let name = if i == 0 { "operator.key".into() } else { format!("producer-{i}.key") };
        let (key, payer) = (load_solana_keypair(self.made.keys_dir.join(name)).unwrap(), load_solana_keypair(self.made.keys_dir.join("payer.key")).unwrap());
        InMemoryLiteSvmL1::new(self.l1.rpc.clone(), &self.manifest, Some(Arc::new(payer)), Some(Arc::new(key))).unwrap()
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
        assert_eq!(s.proposed[&slot][&b.producer].0.batch, b.batch);
        assert_eq!(s.locked[&b.seq].0, b.batch);
    }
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
        let one_round = s.together.iter().all(|t| s.proposed[t].values().all(|b| b.1 == 0));
        (one_round && s.together.contains(&s.blocks()[n as usize].slot())).then_some(n)
    });
    let n = n.expect("a batch of one of the two");
    let rivals: Vec<&(Block, u8)> = s.proposed.values().flat_map(|p| p.values()).filter(|b| b.0.seq == n).collect();
    let first: Vec<&Block> = rivals.iter().filter(|b| b.1 == 0).map(|b| &b.0).collect();
    assert!(first.len() > 1);
    // All that have heard both take the same one (Lean `canonicalTip_congr`).
    let b = &s.blocks()[n as usize];
    let best = s.producer(0).chain().unwrap().choose(first.iter().copied().filter(|x| s.together.contains(&x.slot()))).unwrap();
    assert_eq!(best.batch, b.batch, "another of two winners than everybody's");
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
        s.feed(p, NodeIn::Net { from: PeerId::Producer(1), msg: WireMsg::ChainBlocks { blocks_hex: blocks_hex.clone() } });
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
        // The compact mode at 24 seats: 14 bits a coefficient of the one ciphertext, ten bytes a seat, the tag and the binding.
        assert_eq!(good.3, 5 * 256 * 14 / 8 + 24 * 10 + 16 + 32 + blind_payload(&s.pay(&u[0], home, sent, 1)).len());
        s.until("an answer to both", 60_000, |s| s.replies.contains_key(&good.0) && s.replies.contains_key(&bad.0));
        if s.replies[&good.0].is_ok() && s.replies[&bad.0].is_ok() && s.locked[&good.1].1.len() == 2 {
            let set = status["slot_orders"]["key_set_bytes"].as_u64().unwrap();
            break (was, good.1, [good.2, bad.2], slot_fees(&asks.prices, set, good.3, asks.bits, asks.tip).unwrap());
        }
        println!("  that round was not theirs: {:?} {:?}", s.replies[&good.0].as_ref().err(), s.replies[&bad.0].as_ref().err());
    };
    let mut want = tickets.to_vec();
    want.sort_unstable();
    assert_eq!(s.locked[&lane_seq].1, want);
    // A member signs, for the locked batch, a key that is not its seat's. Whoever has the batch says so, and its own keys were said nothing of.
    assert!(s.alerts.iter().all(|a| a.1 != "committee_bad_release"));
    let (b, seat) = (s.slotted[&lane_seq].clone(), s.manifest.slot_keys.as_ref().unwrap().seating.of(1).start);
    let member = load_ed25519_signing_key(s.made.keys_dir.join("committee-1.ed25519.key")).unwrap();
    let bad = Given::sign(&member, &b, 1, None, Some(encode_slot_keys(&vec![(b.pair, Release { member: seat as usize, bytes: vec![0x44; 640] })])));
    let answer = |g: &Given| WireMsg::TicketReleaseReply {
        member: g.member, seq: lane_seq, round: b.lane.round, release_wire_hex: None, slot_key_hex: g.slot_keys.as_ref().map(hex::encode), signature_hex: Some(hex::encode(g.signature)),
    };
    // Nobody's word but its own: the same keys under another's signature are refused and say nothing of the member.
    let forged = Given { signature: Given::sign(&user(0), &b, 1, None, bad.slot_keys.clone()).signature, ..bad.clone() };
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
    let grow = |s: &mut Sim, what: &str, n: usize| {
        let to = s.blocks().len() + n;
        s.until(what, 120_000, |s| s.blocks().len() >= to && s.agree());
    };
    s.jump(cutoff + 5);
    grow(s, "blocks after the cutoff", 4);
    let (early, late): (Vec<_>, Vec<_>) = s.blocks().iter().map(|b| b.header.summary).partition(|h| h.global_slot < cutoff);
    let gathered = early.last().unwrap().next_seed_eta;
    assert!(late.len() >= 3 && late.iter().all(|h| (h.epoch, h.next_seed_eta) == (0, gathered)), "a draw after the cutoff moved the next seed");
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
        grow(s, "blocks of the next epoch", 4);
        let of: Vec<&Block> = s.blocks().iter().filter(|b| b.header.summary.epoch == e).collect();
        assert!(of.len() >= 3);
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
}

/// A chain from the start whose blocks are at the slots that `at` takes, signed with the key of producer `by`. Nobody won its slots.
fn forged(s: &Sim, by: usize, at: impl Fn(u64) -> bool, n: usize) -> Vec<Block> {
    let name = if by == 0 { "operator.key".into() } else { format!("producer-{by}.key") };
    let key = load_ed25519_signing_key(s.made.keys_dir.join(name)).unwrap();
    let _ = vrf_secret(&key);
    let dir = tempfile::tempdir().unwrap();
    let mut c = solana_squared_node::core::Chain::open(s.manifest.producers.as_ref().unwrap(), s.manifest.handoff().unwrap().instance, s.manifest.bin_profile(), dir.path().into()).unwrap();
    for slot in (1..).filter(|t| at(*t)).take(n) {
        let b = c.unproved(&key, slot, [slot, 1, 2, 3], [slot as u8; 50]).unwrap();
        c.lock(b).unwrap();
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
        let mut c = Chain::open(&of, [7; 32], dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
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
            let b = c.unproved(by, slot, [slot, 9, 9, 9], [slot as u8; 50]).unwrap();
            c.lock(b).unwrap();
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
    for b in ours.blocks() {
        node.told(b.clone()).unwrap();
    }
    assert_eq!(node.consider(old.blocks(), now), Ok(Verdict::Worse));
    assert_eq!(node.tip().root(), ours.tip().root());
    // One that is denser as well would be taken, if its slots had been won.
    assert_eq!(node.consider(dense.blocks(), now), Err("a block without its proof".into()));
    assert_eq!(node.tip().root(), ours.tip().root());
    // The other way round, whoever was told the old keys' chain first gives it up for the honest one, once that is proved.
    let mut misled = open("misled");
    for b in old.blocks() {
        misled.told(b.clone()).unwrap();
    }
    assert_eq!(misled.consider(ours.blocks(), now), Err("a block without its proof".into()));
    // Whoever saw the committee's locks does not weigh at all.
    let mut there = make("there", &keys[0], &|_| 2_000);
    let e = there.consider(dense.blocks(), now).unwrap_err();
    assert!(e.contains("against the lock"), "{e}");
    // One that began at a later block has nothing to say of what was before it, and no chain that parts there takes it back.
    let mut late = open("late");
    let from = 300;
    late.told_from(ours.blocks()[from].clone());
    assert_eq!(late.lock(ours.blocks()[3].clone()), Ok(()));
    assert!(late.lock(dense.blocks()[from].clone()).is_err() && late.consider(dense.blocks(), now).is_err());
    assert_eq!(late.consider(&dense.blocks()[..from], now), Ok(Verdict::Known));
    late.lock(ours.blocks()[from + 1].clone()).unwrap();
    assert_eq!((late.next_seq(), late.tip().root()), (from as u64 + 2, ours.blocks()[from + 1].header.root()));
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
        let mut c = Chain::open(&of, [7; 32], dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
        c.set_clock(0, 1);
        c.stakes_at(1, of.stakes().unwrap());
        c
    };
    let (sub, now) = (SSQ.sub_window_slots, SSQ.slots_per_epoch + 12 * SSQ.sub_window_slots);
    // `c` with a block of `by` at every `every`-th slot from `from` up to `to`.
    let grow = |c: &mut Chain, by: &SigningKey, from: u64, to: u64, every: u64| {
        for slot in (from..to).step_by(every as usize) {
            let b = c.unproved(by, slot, [slot, 9, 9, 9], [slot as u8; 50]).unwrap();
            c.lock(b).unwrap();
        }
    };
    // The outage is sub-windows 21 to 32. The fork leaves at sub-window 34.
    let mut shared = open("shared");
    grow(&mut shared, &keys[0], 2_000, 21 * sub, 2_000);
    grow(&mut shared, &keys[0], 33 * sub, 34 * sub, 2_000);
    let from = |name: &str| {
        let mut c = open(name);
        shared.blocks().iter().for_each(|b| c.lock(b.clone()).unwrap());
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
    ours.blocks().iter().for_each(|b| node.told(b.clone()).unwrap());
    let parted = shared.blocks().len();
    let c = node.fork_cert(parted as u64, &fork.blocks()[parted..]).unwrap();
    let (start, end) = c.window(&SSQ, &a, &b);
    let (left, right) = c.counts(&SSQ, &a, &b);
    println!("fork in sub-window {}, compared on slots {start} to {end}: {left} blocks against {right}; {} and {} records after {} shared", c.fork_at(&SSQ, &a, &b), c.left.len(), c.right.len(), c.shared.len());
    assert!(c.check(&a, &b), "{:?} {:?} {:?}", c.shared, c.left.first(), c.right.first());
    assert_eq!((c.fork_at(&SSQ, &a, &b), start, end), (34, 40 * sub as u128, 55 * sub as u128));
    // The same from the chains' whole records, as a node that kept every header has them.
    let whole = |c: &Chain| {
        let mut at = Chain::open(&of, [7; 32], dsig_binfield::BinZkProfile::Everyday80, dir.path().join("none")).unwrap().tip().clone();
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
    assert_eq!(node.consider(fork.blocks(), now), Ok(Verdict::Worse));
    assert_eq!(node.tip().root(), ours.tip().root());
    // The other way round, whoever was told the fork first would give it up for the honest chain, once that is proved.
    let mut misled = open("misled");
    fork.blocks().iter().for_each(|b| misled.told(b.clone()).unwrap());
    assert_eq!(misled.consider(ours.blocks(), now), Err("a block without its proof".into()));
}

/// Whoever has the certificate of a block takes no chain without it, however long and dense that one is. The same chain is taken by a node that has no
/// certificate, but for its proofs, which nobody could make here.
#[test]
fn a_better_chain_without_the_certified_block_is_not_taken() {
    use solana_squared_node::core::{Chain, ProducerEntry, ProducersConfig, vrf_pubkey_hex};
    let keys: Vec<SigningKey> = (1..=2).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
    let entry = |k: &SigningKey, stake| ProducerEntry { ed25519_pubkey_hex: hex::encode(address(k)), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(k)), stake, endpoint: String::new() };
    let of = ProducersConfig { seed_hex: "05".repeat(32), list: vec![entry(&keys[0], 80), entry(&keys[1], 20)] };
    let dir = tempfile::tempdir().unwrap();
    let open = |name: &str| {
        let mut c = Chain::open(&of, [7; 32], dsig_binfield::BinZkProfile::Everyday80, dir.path().join(name)).unwrap();
        c.set_clock(0, 1);
        c
    };
    let grow = |c: &mut Chain, by: &SigningKey, from: u64, every: u64, n: u64| {
        for slot in (0..n).map(|i| from + i * every) {
            let b = c.unproved(by, slot, [slot, 9, 9, 9], [slot as u8; 50]).unwrap();
            c.lock(b).unwrap();
        }
    };
    let (mut ours, mut fork) = (open("ours"), open("fork"));
    grow(&mut ours, &keys[0], 40, 40, 6);
    fork.lock(ours.blocks()[0].clone()).unwrap();
    grow(&mut fork, &keys[1], 41, 1, 60);
    let node = |name: &str| {
        let mut c = open(name);
        ours.blocks().iter().for_each(|b| c.told(b.clone()).unwrap());
        c
    };
    // It would take the longer one, if that had proofs.
    assert_eq!(node("without").consider(fork.blocks(), 400), Err("a block without its proof".into()));
    let refused = Err("a chain without a block that the stake certified".to_string());
    let third = ours.signed_digest(&ours.blocks()[2]);
    let mut c = node("with");
    c.certify(2, third).unwrap();
    assert_eq!((c.done(), c.consider(fork.blocks(), 400)), (3, refused.clone()));
    // One that goes on from the certified block is as good as before.
    let mut later = open("later");
    ours.blocks()[..3].iter().for_each(|b| later.lock(b.clone()).unwrap());
    grow(&mut later, &keys[1], 130, 1, 60);
    assert_eq!(c.consider(later.blocks(), 400), Err("a block without its proof".into()));
    // A node that was on the fork and gets the certificate leaves it, and one that has no block yet does not take it.
    let mut misled = open("misled");
    fork.blocks().iter().for_each(|b| misled.told(b.clone()).unwrap());
    misled.certify(2, third).unwrap();
    assert_eq!(misled.next_seq(), 2);
    let mut new = open("new");
    new.certify(2, third).unwrap();
    assert_eq!(new.consider(fork.blocks(), 400), refused);
    assert_eq!(new.consider(ours.blocks(), 400), Err("a block without its proof".into()));
    // It begins again at the certified block and at no other.
    assert_eq!(new.anchor(Block { proof: None, ..ours.blocks()[2].clone() }), Err("not a later block with its proof".into()));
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
    let (n, blocks) = (done(&s), s.producer(1).chain().unwrap().next_seq());
    s.until("five blocks more", 120_000, |s| s.producer(1).chain().unwrap().next_seq() >= blocks + 5);
    assert_eq!(done(&s), n, "600 of 1,000 are no quorum");
    s.run(20_000);
    assert_eq!(s.settled(), n, "L1 settles what is certified and nothing else");
    assert_eq!(bond(&s), was, "a staker that was away lost something");
    // With its member of the committee away too no batch is locked: the four others have 600 together. Nobody loses anything for that either.
    s.nodes.insert(PeerId::Committee(0), None);
    s.run(2_000);
    let locked = s.producer(1).chain().unwrap().next_seq();
    s.run(15_000);
    assert_eq!(s.producer(1).chain().unwrap().next_seq(), locked, "four of five members are no quorum with less than two thirds of the stake");
    assert_eq!(bond(&s), was);
    s.up(PeerId::Committee(0));
    s.until("a batch by the quorum that is back", 60_000, |s| s.producer(1).chain().unwrap().next_seq() > locked);
    // Those that go down in the meantime have what they signed on their disks.
    s.nodes.insert(PeerId::Producer(2), None);
    s.up(PeerId::Producer(2));
    s.up(PeerId::Producer(0));
    let to = s.producer(1).chain().unwrap().next_seq();
    s.until("the blocks of the meantime to be final", 60_000, |s| done(s) >= to && one_statement(s));
    check_statements(&s);
    s.until("them on L1", 60_000, |s| s.settled() >= to);
    // L1 has the chain of statements that the nodes have.
    let l1 = s.l1.observe_vault().unwrap().certified.unwrap().statement().unwrap();
    assert!(l1.number >= to && s.producer(3).certificate(l1.number).unwrap().named.statement == l1);
    println!("final up to block {to}; {n} before the largest staker went away and {} after it was back", done(&s));
    assert!(s.alerts.is_empty() && s.acts.iter().all(|a| !a.1.starts_with("Slash")), "{:?}", s.alerts);
}

/// A quorum is away for as long as it takes to win more slots than a number has rounds. The number has rounds left when it is back, and goes on at once. Meanwhile whoever has the
/// last proposal keeps it, also when its maker is gone.
#[test]
fn a_long_time_without_a_quorum_uses_up_no_number() {
    let mut s = Sim::with(48, None);
    s.until("batches", 60_000, |s| s.settled() >= 2);
    [PeerId::Producer(0), PeerId::Committee(0)].into_iter().for_each(|p| drop(s.nodes.insert(p, None)));
    s.run(3_000);
    let n = s.producer(1).chain().unwrap().next_seq();
    // One in 67 slots is won by the 600 that are there.
    s.run(300_000);
    assert_eq!(s.producer(1).chain().unwrap().next_seq(), n);
    let rounds = s.proposed.values().flat_map(|p| p.values()).filter(|b| b.0.seq == n).map(|b| b.1).max().unwrap();
    println!("{rounds} rounds of {} in 3,000 slots", s.manifest.max_rounds);
    assert!((8..14).contains(&rounds));
    // Those that made proposals go down, one after another, and come back without them.
    for i in 1..5 {
        s.nodes.insert(PeerId::Producer(i), None);
        s.run(1_000);
        s.up(PeerId::Producer(i));
        s.run(6_000);
    }
    // Then all of them at once.
    let all: Vec<PeerId> = s.nodes.keys().copied().collect();
    all.iter().for_each(|p| drop(s.nodes.insert(*p, None)));
    s.run(1_000);
    all.into_iter().for_each(|p| s.up(p));
    let back = s.now;
    s.until("the number to be locked", 60_000, |s| s.producer(1).chain().unwrap().next_seq() > n);
    println!("locked {} ms after the quorum was back", s.now - back);
    s.until("more batches", 90_000, |s| s.settled() >= n + 2 && s.agree());
    check_chain(&s);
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
    let n = s.settled();
    s.until("blocks by the table that has both", 60_000, |s| s.settled() >= n + 2);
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
    let rounds = s.proposed.values().flat_map(|p| p.values()).filter(|b| b.1 > 0).count();
    println!("seed {seed}: {crashes} crashes, {} batches, {} on L1, {} slots won, {rounds} proposals after a round that failed", s.blocks().len(), s.settled(), s.proposed.len());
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
    let n = s.producer(1).chain().unwrap().next_seq();
    let me = key(&s, 1);
    s.until("a batch of the one that was away", 200_000, |s| s.producer(1).chain().unwrap().blocks().iter().any(|b| b.seq >= n && b.producer == me));
    s.until("it on L1", 60_000, |s| s.settled() > n);
    // And it all starts again from the disk.
    for p in gone {
        s.nodes.insert(p, None);
        s.up(p);
    }
    s.until("one chain", 60_000, Sim::agree);
    println!("{} batches away, and back at {n}; {} on L1", 70, s.settled());
}

/// A producer that signs two blocks for a slot it won loses its stake by its two signatures. The network goes on, with one chain,
/// though it had 400 of the 1,000: what a quorum is measured against is the stake that is left.
#[test]
fn two_blocks_for_one_slot_cost_the_stake() {
    let mut s = Sim::new();
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let before = s.l1.observe_vault().unwrap();
    let me = key(&s, 0);
    s.doubles = Some(load_ed25519_signing_key(s.made.keys_dir.join("operator.key")).unwrap());
    let has = |s: &Sim| s.l1.observe_vault().unwrap().stakers.iter().find(|x| x.key == me).map(|x| x.bonded);
    assert_eq!(has(&s), Some(STAKES[0] * BOND));
    s.until("the stake to be taken", 200_000, |s| has(s).is_none());
    assert_eq!(s.l1.observe_vault().unwrap().staked, before.staked - STAKES[0] * BOND);
    assert!(s.alerts.iter().any(|a| a.1 == "two_blocks"));
    s.doubles = None;
    let n = s.settled();
    s.until("more batches and one chain", 60_000, |s| s.settled() >= n + 3 && s.agree());
    check_chain(&s);
}
