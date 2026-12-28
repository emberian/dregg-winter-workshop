// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scenarios ([`super::scenario`]) of five producers, and of seven seats, with unequal stakes.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so CHAOS_SEEDS=0..200 cargo test -p solana-squared-node --test samasika_consensus storm::sweep -- --ignored --nocapture

use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use super::scenario::{self, Came, Family, Kind, MOST, Receipts, Scenario, Sealed, Step, Told, UNIT, Way, World, Hands, Wrong};
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::shielded_amm::{Owned, note_asset};
use solana_squared_node::book::{PublicPart, intent_of};
use solana_squared_node::note_history::Told as History;

use super::trader::{Trader, asks_ticket, envelope, usd};
use super::*;

/// The slots of the producers that go by without a winner less than once in 2^40 times, when all the stake is there: one is won with a chance of 1 in 40, and (39/40)^1096 is less than that.
const DRY: u64 = 1_096;

/// A block has to reach everybody within four of the ledger's slots (`docs/guide/consensus.md`, "The length of a slot"), so nobody is slower than this once the storm is over. Where the members hear of
/// each block only after the next is made, for good, every lock is behind the tip, and a block with something in it stands on a locked one: then all are empty, and L1's queue is never taken in.
const REACHES: u64 = 4 * SLOT * L1_SLOT;

const PAYERS: std::ops::Range<usize> = 0..4;
const SEALER: usize = 4;
const AFTER: usize = 5;

impl Sim {
    /// L1 as node `p` sees it.
    pub(super) fn seen(&self, p: PeerId) -> L1VaultSnapshot {
        self.weather.seen(p).unwrap_or_else(|| self.l1.observe_vault().unwrap())
    }

    /// Node `p` sends L1 a transaction.
    pub(super) fn submits(&mut self, p: PeerId, a: L1Action) {
        // The weather draws from the simulation's own numbers.
        let w = std::mem::take(&mut self.weather);
        let way = w.way(|n| self.below(n));
        self.weather = w;
        match way {
            Way::Lost => self.acts.push((p, "lost".into(), Err("lost".into()))),
            Way::Lands { late: 0, answered } => self.lands(p, &a, answered),
            Way::Lands { late, answered } => self.at(self.now + L1_SLOT * late, Event::Lands(p, a, answered)),
        }
    }

    /// Node `p` goes down for `ms`, if it is up. What its own threads were at is lost with it.
    pub(super) fn falls(&mut self, p: PeerId, torn: bool, ms: u64) {
        if self.nodes.insert(p, None).flatten().is_none() {
            return;
        }
        self.queue.retain(|_, e| !matches!(e, Event::Give(q, _) if *q == p));
        if torn {
            let dir = self.dir.path().join(format!("{p:?}"));
            scenario::tear(dir, |n| self.below(n));
        }
        self.at(self.now + ms, Event::Up(p));
    }
}

/// A request, whom it was sent to, and since when that one was up.
#[derive(Clone, Copy)]
struct Asked {
    id: u64,
    to: PeerId,
    born: u64,
}

struct Payment {
    user: usize,
    number: usize,
    action: MempoolAction,
    asked: Vec<Asked>,
    stale: bool,
    /// In an envelope. That it was opened does not say that the payment ran.
    sealed: bool,
    /// A member was asked to list it, and nobody answers for it.
    listed: bool,
}

struct Blind {
    number: usize,
    fees: [u64; 2],
    asked: Asked,
}

/// Networks whose keys are drawn from a number, so that the same producers win the same slots whenever a seed is run again. A scenario has a copy of the one of its seed: beside a key is what it signed.
#[derive(Default)]
pub(super) struct Made([[OnceLock<(GeneratedCluster, tempfile::TempDir)>; 7]; 4]);

/// Batches that an epoch has numbers for.
const SEQS: u64 = 96;

/// The same where somebody is away for more batches than anybody keeps, with their proofs or on the clock with turns.
fn seqs(long: bool) -> u64 {
    if long { 240 } else { SEQS }
}

/// Whether a scenario takes longer than any that [`Scenario::draw`] makes.
fn is_long(of: &Scenario) -> bool {
    of.storm > 200_000
}

/// Among how many the keys of slot encryption are shared out.
fn shares(kind: Kind) -> u32 {
    match kind {
        Kind::Seats => 20,
        Kind::Public => 16,
        _ => 5,
    }
}

thread_local! {
    /// The network that the next [`Sim`] here has a copy of, if it is not to have new keys.
    static NEXT: RefCell<Option<(GeneratedCluster, bool)>> = const { RefCell::new(None) };
}

/// The keys and configurations by `o`, or those that a scenario has for its simulation.
pub(super) fn made(o: &KeygenOptions, prove: bool) -> (GeneratedCluster, bool) {
    let Some((of, proof)) = NEXT.take() else {
        return (solana_squared_node::cli::generate_network(o, o.agent_lamports > 0).unwrap(), prove);
    };
    let (from, to) = (of.network.parent().unwrap(), o.out_dir.clone());
    std::fs::create_dir_all(&to).unwrap();
    copied(from, &to.canonicalize().unwrap(), from, &to.canonicalize().unwrap());
    let there = |p: &PathBuf| to.canonicalize().unwrap().join(p.strip_prefix(from).unwrap());
    let all = |l: &[PathBuf]| l.iter().map(there).collect();
    (GeneratedCluster {
        manifest: of.manifest.clone(), keys_dir: there(&of.keys_dir), network: there(&of.network), sequencer: there(&of.sequencer), producers: all(&of.producers), committee: all(&of.committee),
        provers: all(&of.provers), watchtower: there(&of.watchtower), light_client: there(&of.light_client), cluster: there(&of.cluster),
    }, proof)
}

/// Copy the files of `dir` to `to`. A configuration that names a file below `was` names the one below `is`.
fn copied(dir: &Path, to: &Path, was: &Path, is: &Path) {
    for e in std::fs::read_dir(dir).unwrap().map(Result::unwrap) {
        let (from, to) = (e.path(), to.join(e.file_name()));
        if from.is_dir() {
            std::fs::create_dir_all(&to).unwrap();
            copied(&from, &to, was, is);
        } else if from.extension().is_some_and(|x| x == "toml") {
            std::fs::write(&to, std::fs::read_to_string(&from).unwrap().replace(was.to_str().unwrap(), is.to_str().unwrap())).unwrap();
        } else {
            std::fs::copy(&from, &to).unwrap();
        }
    }
}

impl Made {
    fn of(&self, (kind, seed, proved, long): (Kind, u64, bool, bool), two_gear: bool) -> GeneratedCluster {
        let n = match kind {
            Kind::Public => 6,
            Kind::Seats => 4 + seed as usize % 2,
            _ => seed as usize % 4,
        };
        let make = || {
            let dir = tempfile::tempdir().unwrap();
            let mut o = options(kind.stakes(), seqs(long), shares(kind), dir.path());
            if proved {
                o.execution = solana_squared_node::config::L1ExecutionKind::in_room(solana_squared_node::cli::ROOM);
                // The vault's program opens none that takes proofs and has no time after which it is wound out.
                o.wind_slots = KeygenOptions::new(dir.path().join("net")).wind_slots;
                // Its people seal orders to the seats' own keys.
                o.no_lattice_tibe = true;
            }
            (generate_cluster_configs(&KeygenOptions { two_gear, drawn: Some([n as u8 + 1; 32]), lease_slots: kind.lease(), ..o }).unwrap(), dir)
        };
        self.0[usize::from(proved) + 2 * usize::from(long)][n].get_or_init(make).0.clone()
    }
}

/// People with private notes where no step asks for more of them, how often one looks at what became of its order, and for how many of the ledger's slots an order is good that says no time.
const PEOPLE: usize = 4;
const LOOKS: u64 = 500;
const LASTS: u64 = 3_000;

/// An order of the flow curve from private notes, which is in no batch but by a sum of two or more.
struct Offer {
    who: usize,
    sell: bool,
    intent: [u8; 32],
    note: Owned,
    nullifiers: [[u8; 32]; 2],
    asked: Asked,
    at: u64,
    /// The last of the ledger's slots that it is good in.
    until: u64,
    over: bool,
    /// It ran out with nothing done, and its note is to be its owner's as before.
    expired: bool,
}

pub(super) struct Storm<const TWO_GEAR: bool = false> {
    /// Whether the scenario has private orders.
    trades: bool,
    people: Vec<(Trader, Option<Asked>)>,
    /// Who wants to offer something as soon as it can: which side, and for how many slots.
    wants: Vec<(usize, bool, u64)>,
    offers: Vec<Offer>,
    /// The orders that a locked batch has in a sum that it opens, and how many of the locked blocks were read for them.
    summed: BTreeMap<[u8; 32], u64>,
    read: u64,
    again: scenario::ReadAgain,
    s: Sim,
    sender: SlotSender,
    paid: Vec<Payment>,
    blind: Vec<Blind>,
    given: BTreeMap<usize, u64>,
    told: Told,
    receipts: Receipts,
    kind: Kind,
    /// When something was last in the way of a batch of the whole network.
    trouble: u64,
    /// Whether the vault's window has run out.
    over: bool,
    /// Since when nothing is in anybody's way.
    calm: Option<u64>,
    /// What each staker has bonded on L1, and who signs two blocks of a slot or two statements of a number.
    bonds: Vec<([u8; 32], u64)>,
    signs_two: BTreeSet<[u8; 32]>,
    /// Who is gone for good.
    gone: BTreeSet<PeerId>,
    /// The tickets that users asked for, and who seals an envelope as soon as it has one.
    tickets: Vec<(usize, Asked)>,
    seals: Vec<usize>,
    /// When a quorum of the stake was last up, and the most blocks that anybody had seen locked up to [`FLIES`] after that.
    quorate: u64,
    /// When the votes that were cast by then are read.
    flown: u64,
    most: u64,
    /// The batch that is locked and that nobody has opened, and since when, with nothing in the way.
    shut: Option<(u64, u64)>,
    /// The private orders that were sent, and who sends what again.
    old: Vec<([u8; 32], MempoolAction)>,
    /// Who is behind what L1 has in the calm, and since when.
    behind: BTreeMap<PeerId, u64>,
}

/// A batch that is locked is opened one answer of the members later. This is many times that.
const OPENS: u64 = 30_000;

/// See [`Storm::all_keep_up`].
const FAR: u64 = 4;
const LEVELS: u64 = 60_000;

/// Votes that were cast while a quorum was up have made their lock by then.
const FLIES: u64 = 5_000;

impl<const TWO_GEAR: bool> Storm<TWO_GEAR> {
    /// [`DRY`] where whoever signs two loses its stake, and wins no slot from then on.
    fn dry(&self) -> u64 {
        let all: u64 = self.bonds.iter().map(|b| b.1).sum();
        let away: u64 = (0..).zip(self.kind.stakes()).filter(|(i, _)| self.gone.contains(&PeerId::Producer(*i))).map(|s| s.1 * BOND).sum();
        let left = self.bonds.iter().filter(|b| !self.signs_two.contains(&b.0)).map(|b| b.1).sum::<u64>() - away;
        (u128::from(DRY) * u128::from(all) / u128::from(left)) as u64 + 1
    }

    fn count(&mut self, what: &'static str) {
        *self.told.entry(what).or_default() += 1;
    }

    /// The producer that is up and has the most batches.
    fn best(&self) -> Option<PeerId> {
        self.s.nodes.iter().filter(|(p, _)| matches!(p, PeerId::Producer(_))).filter_map(|(p, n)| Some((n.as_ref()?.head()?.seq, *p))).max().map(|b| b.1)
    }

    fn node(&self, p: PeerId) -> &NodeCore {
        self.s.nodes[&p].as_ref().unwrap()
    }

    fn ask(&mut self, to: PeerId, req: RpcRequest) -> Asked {
        Asked { born: self.s.weather.born[&to], to, id: self.s.ask(to, req) }
    }

    fn waits(&self, a: &Asked) -> bool {
        !self.s.replies.contains_key(&a.id) && self.s.weather.born[&a.to] == a.born && self.s.nodes[&a.to].is_some()
    }

    fn came(&self, asked: &[Asked]) -> Came {
        Came::of(&asked.iter().map(|a| self.s.replies.get(&a.id)).collect::<Vec<_>>())
    }

    fn number(&self, user: usize) -> Option<usize> {
        let n = if user == SEALER { self.blind.len() } else { self.paid.iter().filter(|p| p.user == user).count() };
        (n < MOST).then_some(n)
    }

    /// Somebody who makes batches and is up.
    fn someone(&mut self) -> Option<PeerId> {
        let up: Vec<_> = self.s.nodes.iter().filter(|(p, n)| matches!(p, PeerId::Producer(_)) && n.is_some()).map(|n| *n.0).collect();
        (!up.is_empty()).then(|| up[self.s.below(up.len() as u64) as usize])
    }

    fn pay(&mut self, user: usize, stale: bool) {
        let (Some(number), Some(best), Some(to)) = (self.number(user), self.best(), self.someone()) else { return self.count("nobody to ask") };
        let later = self.paid.iter().filter(|p| p.user == user && p.asked.iter().any(|a| self.waits(a))).count() as u64;
        let slot = self.node(best).head().unwrap().ledger.slot + 1;
        let slot = if stale { slot.saturating_sub(1 + self.s.below(3)) } else { slot };
        let action = self.s.pay_by(self.node(best), slot, &super::user(user), [0x20 + user as u8; 32], UNIT << number, later);
        let asked = vec![self.ask(to, RpcRequest::SubmitAction { action: action.clone() })];
        self.paid.push(Payment { user, number, action, asked, stale, sealed: false, listed: false });
        self.count(if stale { "stale" } else { "payments" });
    }

    /// Whoever wants to pay in an envelope and has a ticket seals it, and sends it where the ticket is from.
    fn encloses(&mut self) {
        for user in std::mem::take(&mut self.seals) {
            let Some(at) = self.tickets.iter().position(|t| t.0 == user) else { continue };
            let asked = self.tickets[at].1;
            let told = match self.s.replies.get(&asked.id) {
                Some(Ok(told)) => told.clone(),
                Some(Err(e)) => {
                    println!("{:>7} no ticket: {e}", self.s.now);
                    self.tickets.remove(at);
                    self.count("tickets refused");
                    continue;
                }
                None => {
                    self.seals.push(user);
                    continue;
                }
            };
            let up = self.s.nodes[&asked.to].is_some();
            let (Some(number), Some(best), Some(to)) = (self.number(user), self.best(), if up { Some(asked.to) } else { self.someone() }) else { continue };
            self.tickets.remove(at);
            let slot = self.node(best).head().unwrap().ledger.slot + 1;
            let pay = self.s.pay_by(self.node(best), slot, &super::user(user), [0x20 + user as u8; 32], UNIT << number, 0);
            let (_, action) = envelope(&self.s.manifest, &told, &serde_json::to_vec(&pay).unwrap());
            let asked = vec![self.ask(to, RpcRequest::SubmitAction { action: action.clone() })];
            self.paid.push(Payment { user, number, action, asked, stale: false, sealed: true, listed: false });
            self.count("envelopes");
        }
    }

    /// A ticket for `user`, if it has asked for none.
    fn ticket(&mut self, user: usize) {
        if self.tickets.iter().all(|t| t.0 != user)
            && let Some(to) = self.someone()
        {
            let a = self.ask(to, asks_ticket());
            self.tickets.push((user, a));
        }
    }

    /// Nothing is locked while no quorum of the stake is up.
    fn locks_by_a_quorum(&mut self) {
        let stakes = self.kind.stakes();
        // Whose stake was taken counts for nothing any more, up or down.
        let l1 = self.s.l1.observe_vault().unwrap();
        let has = |i: u32| {
            let key = self.s.manifest.producers.as_ref().unwrap().keys().unwrap()[i as usize];
            let was = self.bonds.iter().find(|b| b.0 == key).map(|b| b.1);
            l1.stakers.iter().find(|x| x.key == key).map(|x| x.bonded) == was
        };
        let stakes: Vec<u64> = (0..).zip(stakes).map(|(i, s)| if has(i) { *s } else { 0 }).collect();
        let up_now: u64 = (0..).zip(&stakes).filter(|(i, _)| self.s.nodes[&PeerId::Committee(*i)].is_some()).map(|s| *s.1).sum();
        // Of those that are up now. The one that has the most may be down, or everybody.
        let locked = self.s.live().filter_map(|n| n.1.chain()).map(|k| k.locked()).max().unwrap_or(0);
        if 3 * up_now > 2 * stakes.iter().sum::<u64>() {
            (self.quorate, self.flown) = (self.s.now, self.s.votes_fly);
        }
        // Those that a quorum cast may be read later, by whoever is slow.
        if self.s.now <= self.quorate.max(self.flown) + FLIES {
            self.most = self.most.max(locked);
        }
        if locked > self.most {
            let who: Vec<_> = self.s.live().filter_map(|n| Some((n.0, n.1.chain()?.locked()))).filter(|n| n.1 > self.most).collect();
            let up = |p: &PeerId| self.s.weather.born[p];
            panic!("block {} was locked while members with {up_now} of {} were up, and no more for {} ms: {:?} have it; its lock {:?}, the votes for it {:?}, and the members are up since {:?}", self.most, stakes.iter().sum::<u64>(), self.s.now - self.quorate,
                who, self.s.locks.get(&self.most), self.s.votes(self.most), (0..stakes.len() as u32).map(|i| up(&PeerId::Committee(i))).collect::<Vec<_>>());
        }
    }

    /// Whoever locks a batch opens it: while a quorum of the stake is up and nothing is in its way, no batch stays locked and shut.
    fn opens_what_it_locks(&mut self) {
        let locked = self.s.live().filter_map(|n| n.1.chain()).map(|k| k.locked()).max().unwrap_or(0);
        let open = self.s.live().filter(|n| matches!(n.0, PeerId::Producer(_))).filter_map(|n| n.1.head()).map(|h| h.seq).max().unwrap_or(0);
        if open >= locked {
            self.shut = None;
            return;
        }
        let since = self.shut.filter(|s| s.0 == open).map_or(self.s.now, |s| s.1).max(self.trouble);
        self.shut = Some((open, since));
        assert!(self.s.now - since < OPENS, "at {} ms batch {open} has been locked for {OPENS} ms, more than two thirds of the stake are up with nothing in their way, and nobody has opened it", self.s.now);
    }

    /// Whoever is up in the calm comes level with the others: nobody stays more than [`FAR`] batches behind what L1 has for [`LEVELS`]. The others go on without it, so nothing else shows it: a node on a slow
    /// link once asked for more than the link takes, and was further behind each minute.
    fn all_keep_up(&mut self) {
        let Some(calm) = self.calm else { return };
        let on_l1 = self.s.settled();
        // The chain, and in a producer the state that it makes batches from: one that stood at an old batch for good had all the blocks.
        let behind = |p: PeerId, n: &NodeCore| {
            n.chain().is_some_and(|k| k.locked() + FAR < on_l1) || matches!(p, PeerId::Producer(_)) && n.head().is_some_and(|h| h.seq + FAR < on_l1)
        };
        let late: Vec<PeerId> = self.s.live().filter(|(p, n)| behind(*p, n)).map(|n| n.0).collect();
        self.behind.retain(|p, _| late.contains(p));
        for p in late {
            let since = (*self.behind.entry(p).or_insert(self.s.now)).max(calm);
            assert!(self.s.now < since + LEVELS, "{p:?} has been more than {FAR} batches behind L1 since {since} ms, and the storm was over at {calm} ms: {}", self.node(p).status());
        }
    }

    /// Seal an order to the round that is open, with nothing asked for before but the columns.
    fn seal(&mut self) {
        let (Some(number), Some(to)) = (self.number(SEALER).filter(|n| *n < 6), self.best()) else { return };
        if self.blind.iter().any(|b| self.waits(&b.asked)) {
            return;
        }
        let a = self.ask(to, RpcRequest::GetSlotColumns);
        let status = self.node(to).status();
        let Some(Ok(columns)) = self.s.replies.get(&a.id).cloned() else { return self.count("rounds that were not open") };
        if status["slot_orders"].is_null() {
            return self.count("rounds that were not open");
        }
        let (u, n) = (super::user(SEALER), self.node(to));
        let p = |k: &str| status["prices"][k].as_u64().unwrap();
        let asks = Asks { bits: transfer_bits(1, 1), tip: 10, prices: Prices { byte: p("byte"), bit: p("bit"), margin: p("margin") } };
        let (head, inst) = (n.head().unwrap(), n.env().inst);
        let (slot, nonce) = (head.ledger.slot + 1, head.ledger.get(&key_of(&address(&u))).unwrap().as_vk().unwrap().nonce);
        let hidden = self.s.pay_by(n, slot, &u, [0x20 + SEALER as u8; 32], UNIT << number, 1);
        let by = Payer { key: &u, account: key_of(&address(&u)), commitment: PLAIN, nonce, slot };
        let (lane, ticket, ct) = self.sender.seal(&columns, &address(&u), &blind_payload(&hidden)).unwrap();
        let bytes = ct.len();
        let o = self.sender.order(&inst, &by, &asks, (lane, ticket, ct)).unwrap();
        let fees = slot_fees(&asks.prices, status["slot_orders"]["key_set_bytes"].as_u64().unwrap(), bytes, asks.bits, asks.tip).unwrap();
        let mut w = BinWriter::new();
        write_sealed_order(&mut w, &o);
        let action = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) };
        let asked = self.ask(to, RpcRequest::SubmitAction { action });
        self.blind.push(Blind { number, fees, asked });
        self.count("sealed orders");
    }

    // --- Private orders ---

    /// Everybody looks at the ledger as a wallet does, at the producer that has the most batches: which notes are theirs, and what is spent and what waits.
    fn looks(&mut self) {
        let read = self.again.look(self.s.live());
        *self.told.entry("states read again").or_default() += read;
        if self.s.now % LOOKS == 0 {
            self.looks_now();
        }
    }

    fn looks_now(&mut self) {
        let Some(best) = self.best().filter(|_| self.trades) else { return };
        if self.node(best).head().is_none_or(|h| h.seq == 0) {
            return;
        }
        let operator = PeerId::Producer(0);
        for i in 0..self.people.len() {
            let none = self.people[i].1.is_none_or(|a| !self.waits(&a) && !matches!(self.s.replies.get(&a.id), Some(Ok(_))));
            if none && self.s.nodes[&operator].as_ref().is_some_and(|n| n.head().is_some_and(|h| h.seq > 0)) {
                let to = self.people[i].0.address();
                self.people[i].1 = Some(self.ask(operator, RpcRequest::SubmitAction { action: MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(to.0) } }));
            }
        }
        let (a, b) = (self.ask(best, RpcRequest::GetNoteHistory { had: [0; 3] }), self.ask(best, RpcRequest::GetDeskState));
        // A node that is behind L1 answers later.
        let (Some(Ok(notes)), Some(Ok(desk))) = (self.s.replies.remove(&a.id), self.s.replies.remove(&b.id)) else { return };
        let t: History = serde_json::from_value(notes).unwrap();
        let node = self.s.nodes[&best].as_ref().unwrap();
        self.people.iter_mut().for_each(|p| p.0.look(node, &t.records));
        let texts = |v: &Value| v.as_array().into_iter().flatten().filter_map(|x| x.as_str().map(str::to_string)).collect::<BTreeSet<_>>();
        let spent = texts(&desk["of"]["spent"]);
        let window: BTreeMap<String, bool> = desk["window"].as_array().into_iter().flatten().map(|w| (w["intent"].as_str().unwrap_or_default().to_string(), w["shut"].is_string())).collect();
        self.sums(best);
        let slot = self.node(best).head().unwrap().ledger.slot;
        for i in 0..self.offers.len() {
            let o = &self.offers[i];
            if o.over {
                continue;
            }
            let (shut, said) = (window.get(&hex::encode(o.intent)).copied(), self.s.replies.get(&o.asked.id));
            let end = if o.nullifiers.iter().any(|n| spent.contains(&hex::encode(n))) {
                "private orders paid"
            } else if self.unpaid_sum(o, &desk, shut).unwrap_or_else(|e| panic!("{e}")) {
                "private orders that met no price"
            } else if shut == Some(true) || matches!(said, Some(Err(e)) if e.contains("in a sum that was opened")) {
                panic!("a private order of {} ms was opened, and no locked batch has it: its owner heard {said:?}", o.at)
            } else {
                match said {
                    Some(Err(e)) if e.starts_with(solana_squared_node::core::MAY_HAVE_RUN) => "private orders of which nobody knows",
                    Some(Err(e)) => {
                        println!("{:>7} an order is refused: {e}", self.s.now);
                        "private orders refused"
                    }
                    None if !self.waits(&o.asked) => "private orders of which nobody knows",
                    // No batch of a later slot takes it, and the newest state has it in no sum.
                    _ if slot > o.until && shut.is_none() => "private orders that ran out",
                    _ => continue,
                }
            };
            let (who, used) = (o.who, o.note.note.commitment());
            (self.offers[i].over, self.offers[i].expired) = (true, end == "private orders that ran out");
            if end == "private orders paid" {
                self.people[who].0.notes.retain(|n| n.note.commitment() != used);
            }
            self.count(end);
        }
        for (who, sell, lasts) in std::mem::take(&mut self.wants) {
            if self.offers.iter().any(|o| o.who == who && !o.over) {
                self.count("private orders not made: one is out");
                continue;
            }
            let (side, gives, amount, tick) = if sell { (FlowSide::Sell, usd(self.node(best)), 200_000_000, 50) } else { (FlowSide::Buy, NATIVE, SOL, 80) };
            let note = self.people[who].0.notes.iter().filter(|o| o.note.asset_id == note_asset(gives) && o.note.amount >= amount).max_by_key(|o| o.note.amount).copied();
            let Some((note, to)) = note.zip(self.someone()) else {
                self.wants.push((who, sell, lasts));
                continue;
            };
            let lasts = if lasts == 0 { LASTS } else { lasts };
            let (action, _, nullifiers) = self.people[who].0.offer_of(self.s.nodes[&best].as_ref().unwrap(), side, &note, amount, tick, lasts);
            let (intent, until) = (intent_of(&action).unwrap(), self.node(best).head().unwrap().ledger.slot + 1 + lasts);
            let asked = self.ask(to, RpcRequest::SubmitAction { action: action.clone() });
            self.old.push((intent, action));
            self.offers.push(Offer { who, sell, intent, note, nullifiers, asked, at: self.s.now, until, over: false, expired: false });
            self.count("private orders");
        }
    }

    /// The order has not been paid. Did its sum open without a match?
    fn unpaid_sum(&self, o: &Offer, desk: &Value, shut: Option<bool>) -> Result<bool, String> {
        let Some(&seq) = self.summed.get(&o.intent) else { return Ok(false) };
        let said = self.s.replies.get(&o.asked.id);
        if shut != Some(true) && !matches!(said, Some(Ok(v)) if v["waits"] == false) {
            // A resting order keeps its first "waits" reply. When a later sum opens without
            // a match, the certified desk drops the intent and lists the two nullifiers together.
            let batches = desk["batches"].as_str().and_then(|s| s.parse::<u64>().ok());
            if shut.is_some() || batches.is_none_or(|n| n <= seq) || !o.nullifiers.iter().all(|n| self.summed.get(n) == Some(&seq)) {
                return Ok(false);
            }
            let [a, b] = o.nullifiers.map(hex::encode);
            if !desk["openedNotes"].as_array().is_some_and(|ns| ns.chunks_exact(2).any(|p| p[0] == a && p[1] == b)) {
                return Ok(false);
            }
        }
        // Every buyer here takes a higher price than any seller asks for.
        if self.offers.iter().any(|x| x.sell != o.sell && self.summed.get(&x.intent) == Some(&seq)) {
            return Err(format!("a private order of {} ms was in the sum of batch {seq} with one of the other side that takes its price, and it is not paid: its owner heard {said:?}", o.at));
        }
        Ok(true)
    }

    /// Read the locked blocks since the last look for the orders that they have in a sum that is opened.
    fn sums(&mut self, best: PeerId) {
        // As far as the state goes that this one shows: the lock of a batch opens it, and that takes the members' answers.
        let node = self.node(best);
        let to = node.chain().unwrap().locked().min(node.head().map_or(0, |h| h.seq));
        while self.read < to {
            let seq = self.read;
            // Whoever began at a later block has not this one.
            let Some((root, empty)) = self.s.live().filter_map(|(_, n)| n.chain()).find_map(|k| Some((k.block(seq).filter(|_| k.locked() > seq)?.batch, k.empty_at(seq).is_some()))) else { return };
            let public = self.s.live().find_map(|(_, n)| n.body(&root)).map(|b| PublicPart::from_bytes(&b.public).unwrap());
            match public {
                Some(p) => {
                    for action in p.flow_items.iter().map(|i| &p.items[*i as usize].action) {
                        let intent = intent_of(action).expect("a summed item is an order");
                        assert_eq!(self.summed.insert(intent, seq), None, "an order is in the sum of batch {seq}, and in an earlier one");
                        let notes = solana_squared_node::book::spends(action).expect("a summed order has two input nullifiers");
                        if let Some(o) = self.offers.iter().find(|o| o.intent == intent) {
                            assert_eq!(notes, o.nullifiers, "batch {seq} names the order with different inputs");
                        }
                        for note in notes {
                            assert_eq!(self.summed.insert(note, seq), None, "a note is in the sum of batch {seq}, and in an earlier one by another order");
                        }
                    }
                }
                None if empty => {}
                // Nobody keeps a batch for ever; one that was locked a moment ago comes with the next look.
                None if seq + 32 < to => self.count("batches that nobody has any more"),
                None => return,
            }
            self.read += 1;
        }
    }

    /// How many private orders wait. One alone is in no sum, and two are in the next that is made.
    fn wait(&self) -> usize {
        self.offers.iter().filter(|o| !o.over).count()
    }

    /// An order that was in the sum of a batch with one of the other side is paid by that batch, also where its owner has no answer since the producer that it asked went down. The sum is known when
    /// the batch is opened, and what was paid when it is certified: that comes `most` ms later at the latest.
    fn matched_are_paid(&mut self, most: u64) {
        let begun = self.s.now;
        loop {
            let Some(best) = self.best() else { return };
            self.sums(best);
            let a = self.ask(best, RpcRequest::GetDeskState);
            // A node that is behind L1 answers later.
            let spent: Option<BTreeSet<String>> = match self.s.replies.remove(&a.id) {
                Some(Ok(desk)) => Some(desk["of"]["spent"].as_array().into_iter().flatten().filter_map(|x| x.as_str().map(str::to_string)).collect()),
                _ => None,
            };
            let meets = |o: &Offer| self.summed.get(&o.intent).filter(|seq| self.offers.iter().any(|x| x.sell != o.sell && self.summed.get(&x.intent) == Some(seq)));
            let left: Vec<String> = self.offers.iter().filter_map(|o| meets(o).map(|seq| (o, seq))).filter(|(o, _)| spent.as_ref().is_none_or(|s| !o.nullifiers.iter().any(|n| s.contains(&hex::encode(n)))))
                .map(|(o, seq)| format!("one {} of {} ms, in the sum of batch {seq}", if o.sell { "to sell" } else { "to buy" }, o.at)).collect();
            if left.is_empty() {
                return;
            }
            assert!(self.s.now < begun + most, "private orders that were in a sum with one of the other side that takes their price are not paid {most} ms later: {left:?}");
            self.s.run(LOOKS);
            self.watch();
        }
    }

    /// What is left of the private orders in the calm: an order that waits beside another is in a locked batch that opens their sum, whatever the two ask for. A slot is won in [`DRY`] of them,
    /// and the next one is if that block lost its number to another.
    fn meets(&mut self) {
        let (begun, most) = (self.s.now, 2 * self.dry() * SLOT * L1_SLOT);
        while self.wait() > 1 && self.s.now < begun + most {
            self.s.run(TICK);
            self.watch();
        }
        if self.wait() > 1 {
            for o in self.offers.iter().filter(|o| !o.over) {
                println!("  an order {} of {} ms waits beside another: {:?}", if o.sell { "to sell" } else { "to buy" }, o.at, self.s.replies.get(&o.asked.id));
            }
            let all: String = self.s.live().filter(|n| matches!(n.0, PeerId::Producer(_))).map(|(p, n)| format!("\n{p:?}: {}", n.status())).collect();
            panic!("{} private orders wait beside each other {most} ms after all else was settled, and nothing is in anybody's way; the longest message had {} bytes{all}", self.wait(), self.s.longest);
        }
        self.matched_are_paid(most);
        *self.told.entry("private orders that wait alone").or_default() += u64::from(self.wait() == 1);
    }

    /// An order that ran out with nothing done has spent nothing: its owner spends the note again. Whoever made another order of the same note since has shown as much.
    fn ran_out(&mut self) {
        for i in 0..self.offers.len() {
            let (who, note, expired) = (self.offers[i].who, self.offers[i].note, self.offers[i].expired);
            let used = move |n: &Owned| n.note.commitment() == note.note.commitment();
            if !expired || self.offers[i + 1..].iter().any(|l| l.who == who && used(&l.note)) || !self.people[who].0.notes.iter().any(used) {
                continue;
            }
            let mut ran = None;
            for _ in 0..5 {
                let (Some(to), Some(best)) = (self.someone(), self.best()) else { break };
                let action = self.people[who].0.renew(self.s.nodes[&best].as_ref().unwrap(), &note);
                let a = self.ask(to, RpcRequest::SubmitAction { action });
                self.rests("with a note of an order that ran out");
                ran = self.s.replies.get(&a.id).cloned();
                // One that is made for a slot that another block took is refused.
                if matches!(ran, Some(Ok(_))) {
                    break;
                }
            }
            assert!(matches!(ran, Some(Ok(_))), "a private order of {} ms ran out in no batch, and its owner cannot spend the note again: {ran:?}", self.offers[i].at);
            self.people[who].0.notes.retain(|n| !used(n));
            self.count("notes of orders that ran out, spent again");
        }
    }

    /// Whether more than two thirds of the stake are up and reach each other, seat and producer, with a prover and L1, and hear of a block in time.
    fn fair(&self) -> bool {
        let (s, stakes) = (&self.s, self.kind.stakes());
        let is_up = |p: PeerId| s.nodes[&p].is_some() && !s.wrong.contains_key(&p) && !s.weather.keeps(p);
        let all: Vec<PeerId> = s.nodes.keys().copied().filter(|p| is_up(*p)).collect();
        let whole = |i: u32| {
            let own = [PeerId::Committee(i), PeerId::Producer(i)];
            own.iter().all(|p| is_up(*p) && all.iter().all(|q| !s.weather.parts(*p, *q) && !s.weather.parts(*q, *p)))
        };
        let (there, total): (u64, u64) = ((0..stakes.len() as u32).filter(|i| whole(*i)).map(|i| stakes[i as usize]).sum(), stakes.iter().sum());
        3 * there > 2 * total && is_up(PeerId::Prover(0)) && s.weather.is_fair_to_l1() && s.lost <= 10 && s.weather.slowest() <= REACHES && s.delay.unwrap_or(0) <= REACHES
    }

    /// Whether the vault is stopped for good by its window.
    fn is_over(&self) -> bool {
        let v = self.s.l1.observe_vault().unwrap();
        let block = self.best().and_then(|p| locked(self.node(p)).iter().find(|b| b.seq == v.seq).cloned());
        let body = block.and_then(|b| self.s.live().find_map(|(_, n)| n.body(&b.batch).map(|b| solana_squared_node::book::PublicPart::from_bytes(&b.public).unwrap())));
        // An empty batch leaves L1's queue as it was, and nobody keeps a body for it.
        let empty = self.best().is_some_and(|p| self.node(p).chain().is_some_and(|k| k.locked() > v.seq && k.empty_at(v.seq).is_some()));
        scenario::is_over(&v, body.map(|p| p.inbox + p.deposits.len() as u64).or(empty.then_some(v.inbox)))
    }

    /// What is not done yet: L1 has to have the first `n` batches, and everybody one chain.
    fn owes(&self, n: u64) -> Option<String> {
        let v = self.s.l1.observe_vault().unwrap();
        if v.inbox < v.deposits_total_count {
            return Some(format!("{} entries of L1's queue wait", v.deposits_total_count - v.inbox));
        }
        if v.seq < n {
            return Some(format!("L1 has {} batches of {n}", v.seq));
        }
        let mut waiting: Vec<String> = self.paid.iter().flat_map(|p| p.asked.iter().map(move |a| (p, a))).filter(|x| self.waits(x.1))
            .map(|(p, a)| format!("{} {} of user {}, number {}, sent to {:?}", a.id, if p.listed { "listed payment" } else if p.sealed { "envelope" } else { "payment" }, p.user, p.number, a.to)).collect();
        waiting.extend(self.blind.iter().filter(|b| self.waits(&b.asked)).map(|b| format!("{} a sealed order", b.asked.id)));
        if !waiting.is_empty() {
            return Some(format!("{} requests have no answer: {waiting:?}", waiting.len()));
        }
        (!self.s.agree()).then(|| "there is no one chain and state".into())
    }

    /// Wait until L1 has all that is made now, and nobody waits for anything. A slot is won in [`DRY`] of them, and L1 has another batch at the latest a lease after it is made.
    fn rests(&mut self, when: &str) {
        let made = self.s.live().filter_map(|n| n.1.chain()).map(|k| k.locked()).max().unwrap();
        let most = (self.dry() * SLOT + self.s.manifest.lease_slots) * L1_SLOT;
        let (mut at, mut moved) = (self.s.settled(), self.s.now);
        let begun = self.s.now;
        while let (false, Some(what)) = (self.over, self.owes(made)) {
            if self.s.settled() != at {
                (at, moved) = (self.s.settled(), self.s.now);
            }
            // The chain goes on by itself, so one who waits for something else waits no longer than for a few batches.
            if self.s.now - moved > most || self.s.now - begun > 4 * most {
                let all: String = self.s.live().map(|(p, n)| format!("\n{p:?}: {}", n.status())).collect();
                panic!("{when} L1 has had batch {at} for {} ms, after {} ms, and {what}{all}", self.s.now - moved, self.s.now - begun);
            }
            self.s.run(TICK);
            self.watch();
        }
    }

    /// Hold every receipt to its time: a slot is won in [`DRY`] of them, those of the batches before it in as many again, and L1 has it a lease after that.
    fn receive(&mut self) {
        for a in self.paid.iter().flat_map(|p| &p.asked).chain(self.blind.iter().map(|b| &b.asked)) {
            if let Some(answer) = self.s.replies.get(&a.id) {
                self.receipts.note(a.id, answer, self.s.now);
            }
        }
        let shows = self.s.live().filter(|n| !matches!(n.0, PeerId::Prover(_) | PeerId::Watchtower(_)));
        let everywhere = shows.filter_map(|n| n.1.chain()).map(|k| k.locked()).min().unwrap_or(0).min(self.s.settled());
        let most = (2 * self.dry() * SLOT + self.s.manifest.lease_slots) * L1_SLOT;
        self.receipts.hold(self.s.now, self.calm, everywhere, L1_SLOT, |_| most, &mut self.told);
    }

    fn spent(&self, user: usize) -> (u64, u64) {
        let had = 100 * SOL + self.given.get(&user).copied().unwrap_or(0);
        let (a, has) = (self.s.account(&super::user(user)), self.s.lamports(&super::user(user)));
        (a.nonce, had.checked_sub(has).unwrap_or_else(|| panic!("user {user} has {has} lamports and was given {had}")))
    }

    fn accounts(&mut self) {
        for user in PAYERS.chain([AFTER]) {
            let (nonce, spent) = self.spent(user);
            let ran = scenario::ran(user, nonce, spent);
            let mine: Vec<_> = self.paid.iter().filter(|p| p.user == user).collect();
            assert!(ran.iter().all(|n| mine.iter().any(|p| p.number == *n)), "user {user} never made payments {ran:?}");
            for p in mine {
                let (came, did) = (self.came(&p.asked), ran.contains(&p.number));
                let ok = p.listed || came == Came::Open || (came == Came::Ran) == did || p.sealed && came == Came::Ran;
                assert!(ok && !(p.stale && did), "payment {} of user {user} {}: {came:?}, stale {}, {:?}", p.number, if did { "ran" } else { "did not run" }, p.stale, p.asked.iter().map(|a| self.s.replies.get(&a.id)).collect::<Vec<_>>());
            }
            let sealed = self.paid.iter().filter(|p| p.user == user && p.sealed && ran.contains(&p.number)).count() as u64;
            *self.told.entry("envelopes that ran").or_default() += sealed;
            *self.told.entry("payments that ran").or_default() += ran.len() as u64 - sealed;
        }
        let (nonce, spent) = self.spent(SEALER);
        let all: Vec<Sealed> = self.blind.iter().map(|b| Sealed { came: self.came(&[b.asked]), number: b.number, fees: b.fees.to_vec() }).collect();
        *self.told.entry("orders that ran").or_default() += scenario::orders(SEALER, nonce, spent, &all);
    }
}

impl<const TWO_GEAR: bool> World for Storm<TWO_GEAR> {
    type Made = Made;

    fn begin(of: &Scenario, made: &Made) -> Self {
        NEXT.set(Some((made.of((of.kind, of.seed, of.proved, is_long(of)), TWO_GEAR), of.proved)));
        let mut s = Sim::staked(of.kind.stakes(), seqs(is_long(of)), None, shares(of.kind));
        s.rng = of.seed.wrapping_mul(7_919).wrapping_add(3);
        s.weather.drift = Some(of.drift.iter().copied().collect());
        for (p, how) in &of.wrong {
            let key = |i: u32| load_ed25519_signing_key(s.made.keys_dir.join(if i == 0 { "operator.key".into() } else { format!("producer-{i}.key") })).unwrap();
            match (p, how) {
                (PeerId::Producer(_), Wrong::Jumps) => s.jumps = Some(*p),
                (PeerId::Producer(i), Wrong::TwoBlocks) => s.doubles = Some(key(*i)),
                (PeerId::Producer(i), Wrong::TwoStatements) => s.sign_twice = Some(key(*i)),
                (PeerId::Committee(i), Wrong::Bends) => {
                    let key = load_ed25519_signing_key(s.made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
                    s.hands.insert(*p, Hands::new(key, std::fs::read(s.made.keys_dir.join(format!("committee-{i}.flow.key"))).ok()));
                    s.wrong.insert(*p, *how);
                }
                _ => drop(s.wrong.insert(*p, *how)),
            }
        }
        let v = s.l1.observe_vault().unwrap();
        let people = of.steps.iter().filter_map(|t| if let Step::Rush(n) = t.1 { Some(n as usize) } else { None }).max().unwrap_or(0).max(PEOPLE);
        Storm { trades: of.steps.iter().any(|t| matches!(t.1, Step::Order { .. } | Step::Rush(_))), people: (1..=people as u8).map(|i| (Trader::new(i), None)).collect(), wants: vec![], offers: vec![], summed: BTreeMap::new(), read: 0, again: Default::default(), sender: SlotSender::new(&s.manifest).unwrap(), bonds: v.stakers.iter().map(|x| (x.key, x.bonded)).collect(), signs_two: [&s.doubles, &s.sign_twice].into_iter().flatten().map(address).collect(), s, paid: vec![], blind: vec![], given: BTreeMap::new(), told: Told::new(), receipts: Receipts::default(), kind: of.kind, trouble: 0, over: false, calm: None, gone: BTreeSet::new(), tickets: vec![], seals: vec![], quorate: 0, flown: 0, most: 0, shut: None, old: vec![], behind: BTreeMap::new() }
    }

    fn now(&self) -> u64 {
        self.s.now
    }

    fn pass(&mut self, ms: u64) {
        self.s.run(ms);
    }

    fn does(&mut self, step: &Step) {
        let payer = |n: u64| PAYERS.start + n as usize % PAYERS.len();
        match step {
            Step::Pay(u) => self.pay(payer(*u), false),
            Step::Stale(u) => self.pay(payer(*u), true),
            Step::Again(n) => {
                if let (false, Some(to)) = (self.paid.is_empty(), self.someone()) {
                    let n = *n as usize % self.paid.len();
                    let a = self.ask(to, RpcRequest::SubmitAction { action: self.paid[n].action.clone() });
                    self.paid[n].asked.push(a);
                    self.count("sent again");
                }
            }
            Step::Everything(to) => {
                let up = |s: &Self, p: PeerId| s.s.nodes[&p].is_some();
                let Some(to) = to.filter(|p| up(self, *p)).or_else(|| self.someone()) else { return };
                for n in 0..self.paid.len() {
                    let a = self.ask(to, RpcRequest::SubmitAction { action: self.paid[n].action.clone() });
                    self.paid[n].asked.push(a);
                    self.count("sent again");
                }
                let bad = |o: &Offer| o.over && !o.expired && !self.summed.contains_key(&o.intent);
                let orders: Vec<_> = self.old.iter().filter(|x| self.offers.iter().any(|o| o.intent == x.0 && !bad(o))).map(|x| x.1.clone()).collect();
                for action in orders {
                    self.ask(to, RpcRequest::SubmitAction { action });
                    self.count("private orders sent again");
                }
            }
            Step::Listed { user, member } => {
                let to = PeerId::Committee((*member % self.kind.stakes().len() as u64) as u32);
                let user = payer(*user);
                if self.s.nodes[&to].is_none() { return; }
                let (Some(number), Some(best)) = (self.number(user), self.best()) else { return };
                let slot = self.node(best).head().unwrap().ledger.slot + 2;
                let action = self.s.pay_by(self.node(best), slot, &super::user(user), [0x20 + user as u8; 32], UNIT << number, 0);
                let asked = vec![self.ask(to, RpcRequest::ListAction { action: action.clone() })];
                self.paid.push(Payment { user, number, action, asked, stale: false, sealed: false, listed: true });
                self.count("listed at a member");
            }
            Step::Blind(_) => self.seal(),
            Step::Deposit { user, lamports } => {
                let user = payer(*user);
                self.s.l1.deposit(*lamports, &solana_key(&address(&super::user(user))), None).unwrap();
                *self.given.entry(user).or_default() += lamports;
                self.count("deposits");
            }
            Step::Down { who, torn, after, ms } => {
                for p in who {
                    self.s.at(self.s.now + after, Event::Down(*p, *torn, *ms));
                }
                self.count(if who.len() == self.s.nodes.len() { "everybody down" } else if who.len() > 1 { "several down" } else { "one down" });
            }
            Step::Net { delay, drop, double } => (self.s.delay, self.s.lost, self.s.twice) = (Some(*delay), *drop, *double),
            Step::Order { user, sell, lasts } => self.wants.push((*user as usize % PEOPLE, *sell, *lasts)),
            Step::Rush(n) => {
                self.wants.extend((0..*n as usize).map(|i| (i, i % 2 == 1, 0)));
                self.count("rushes of private orders");
            }
            Step::Ticket(u) => self.ticket(payer(*u)),
            Step::Envelope(u) => {
                self.ticket(payer(*u));
                self.seals.push(payer(*u));
            }
            Step::Gone(p) => {
                self.s.falls(*p, false, 0);
                self.s.queue.retain(|_, e| !matches!(e, Event::Up(q) if q == p));
                self.gone.insert(*p);
                self.count("gone for good");
            }
            // The tests of these are the other network's: here one round is one producer's try.
            Step::Trade { .. } | Step::Dies { .. } | Step::Rival(_) => {}
            Step::Wall { .. } | Step::Slow { .. } | Step::L1 { .. } | Step::Behind { .. } | Step::Reads(_) | Step::Keeps { .. } => {
                self.s.weather.takes(step);
                self.count("walls and L1");
            }
        }
    }

    fn watch(&mut self) {
        self.s.weather.now = self.s.now;
        if !self.fair() {
            self.trouble = self.s.now;
        }
        if self.s.now % LOOKS == 0 && !self.over && self.is_over() {
            // Nobody can make another batch in the place of one that L1 did not get in time. A network that nothing was in the way of for a window stopped by itself.
            let peace = self.s.now - self.trouble;
            assert!(peace < self.s.manifest.lease_slots * L1_SLOT, "L1's queue waited for longer than the vault's window, and nothing was in the way of it for {peace} ms");
            self.over = true;
        }
        self.locks_by_a_quorum();
        self.opens_what_it_locks();
        self.all_keep_up();
        self.encloses();
        self.looks();
        self.receive();
    }

    fn judge(mut self) -> Told {
        (self.s.delay, self.s.lost, self.s.twice) = (None, 0, 0);
        self.s.weather.clears();
        self.s.weather.quickens(REACHES);
        self.s.queue.retain(|_, e| !matches!(e, Event::Down(..)));
        let down: Vec<PeerId> = self.s.nodes.iter().filter(|n| n.1.is_none() && !self.gone.contains(n.0)).map(|n| *n.0).collect();
        down.into_iter().for_each(|p| self.s.up(p));
        let calm = self.s.now;
        if self.is_over() {
            self.count("stopped by the window");
            check_chain(&self.s);
            return self.told;
        }
        // Whoever has not offered yet does not any more.
        self.wants.clear();
        self.calm = Some(calm);
        self.rests("in the calm after the storm");
        // What grew while no quorum was up is empty, and is locked when one is back. If L1's queue has waited for a window by then, that is only seen now.
        if self.over {
            self.count("stopped by the window");
            check_chain(&self.s);
            return self.told;
        }
        *self.told.entry("ms to rest").or_default() += self.s.now - calm;
        self.meets();

        // It goes on.
        let mut ran = false;
        for _ in 0..5 {
            self.pay(AFTER, false);
            self.rests("after all was settled");
            ran = self.came(&self.paid.last().unwrap().asked) == Came::Ran;
            if ran {
                break;
            }
        }
        // One that is signed for a slot that another block took is refused, so there may be more than one try.
        assert!(ran, "no payment runs after all was settled: {:?}", self.s.replies.get(&self.paid.last().unwrap().asked[0].id));
        // That batch is of a later slot than all before it: what ran out by then is out of every state.
        self.looks_now();
        self.ran_out();
        check_chain(&self.s);
        self.accounts();
        // Whoever keeps to the protocol keeps its stake. Who signed two blocks of a slot, or two statements of a number, loses it by those; nobody else loses anything.
        let v = self.s.l1.observe_vault().unwrap();
        for (key, bonded) in &self.bonds {
            let now = v.stakers.iter().find(|x| x.key == *key).map(|x| x.bonded);
            let taken = now != Some(*bonded);
            assert!(taken || !self.s.signed_two.contains(key), "a staker signed two of what it signs one of, the watchtower was sent both, and it keeps its stake: {:?}", self.s.alerts);
            assert!(!taken || self.signs_two.contains(key), "a staker that kept to the protocol had bonded {bonded} and has {now:?}: {:?}", self.s.acts);
            *self.told.entry("stakes taken for two signatures").or_default() += u64::from(taken);
        }
        assert!(!v.frozen, "the vault is frozen");
        *self.told.entry("batches").or_default() += v.seq;
        self.told
    }
}

/// What failed once.
#[test]
fn what_failed_before() {
    scenario::drive::<Storm>(Family::Producers, scenario::kept(Family::Producers));
}

/// The identical retained network faults and accounting checks, with
/// scheduled leaders on demand and private draws during outages.
#[test]
fn two_gear_retained_producers() {
    scenario::drive::<Storm<true>>(Family::Producers, scenario::kept(Family::Producers));
}

/// On the public network's stakes the member with the least cannot reach anybody from the start, and another gives false keys. The first who asks for a ticket waits until the others have signed that the
/// member is silent. From then on tickets are sealed to the four that are left, of whom three open an envelope without the liar.
#[test]
fn envelopes_go_on_without_the_last_member() {
    let away: Scenario = serde_json::from_str(include_str!("the_last_is_away.json")).unwrap();
    let told = scenario::drive::<Storm>(Family::Producers, vec![away]);
    // A payment is signed for one slot of the ledger, and a block that comes between takes that of one of them.
    assert!(told["envelopes"] == 4 && told["envelopes that ran"] >= 2, "{told:?}");
}

/// Scenarios that nobody has seen: others for every change of the code. One that fails goes into `../netsim/kept.tsv` with what mends it.
#[test]
fn some_that_nobody_has_seen() {
    scenario::drive::<Storm>(Family::Producers, scenario::fresh(Family::Producers, 4));
}

#[test]
#[ignore = "a sweep of the harder ones: HARD_SEEDS=<first>..<past the last>"]
fn hard_lottery() {
    scenario::drive::<Storm>(Family::Producers, scenario::asked_hard());
}

#[test]
#[ignore = "a sweep of the harder ones: HARD_SEEDS=<first>..<past the last>"]
fn hard_two_gear() {
    scenario::drive::<Storm<true>>(Family::Producers, scenario::asked_hard());
}

#[test]
#[ignore = "a sweep: CHAOS_SEEDS=<first>..<past the last>"]
fn drawn_two_gear() {
    scenario::drive::<Storm<true>>(Family::Producers, scenario::asked(Family::Producers));
}

#[test]
#[ignore = "a sweep: CHAOS_SEEDS=<first>..<past the last>"]
fn sweep() {
    scenario::drive::<Storm>(Family::Producers, scenario::asked(Family::Producers));
}

/// One buy waits in its own batch. Another buy arrives later. Their sum opens without
/// a seller, so neither note is spent, and the first RPC still says "waits".
#[test]
fn a_resting_buy_leaves_the_queue_when_a_later_sum_has_no_seller() {
    let buy = |user| Step::Order { user, sell: false, lasts: 0 };
    let of = Scenario {
        seed: 9, kind: Kind::Producers, corrupt: 0, wrong: vec![],
        drift: Kind::Producers.nodes().into_iter().map(|p| (p, 0)).collect(),
        storm: 0, steps: vec![(0, buy(2))], ends: false, proved: false,
    };
    let mut w: Storm = Storm::begin(&of, &Made::default());
    let advance = |w: &mut Storm, until: fn(&Storm) -> bool| {
        let end = w.now() + 120_000;
        while !until(w) {
            assert!(w.now() < end, "orders at {} ms: {:?}", w.now(), w.told);
            w.pass(TICK);
            w.watch();
        }
    };
    w.does(&buy(2));
    advance(&mut w, |w| w.offers.len() == 1 && w.s.replies.contains_key(&w.offers[0].asked.id) && w.s.agree());
    let first = w.offers[0].asked.id;
    assert_eq!(w.s.replies[&first].as_ref().unwrap()["waits"], true);
    assert_eq!(w.wait(), 1);
    assert!(!w.summed.contains_key(&w.offers[0].intent));
    let before = w.s.producer(0).head().unwrap().seq;
    assert_eq!(w.s.producer(0).head().unwrap().window[0].intent, w.offers[0].intent);
    w.does(&buy(0));
    advance(&mut w, |w| w.offers.len() == 2 && w.offers.iter().all(|o| w.summed.contains_key(&o.intent) && w.s.replies.contains_key(&o.asked.id))
        && w.s.agree() && w.s.settled() > w.summed[&w.offers[0].intent]);
    w.looks_now();
    let seq = w.summed[&w.offers[0].intent];
    assert!(seq >= before);
    assert_eq!(w.summed[&w.offers[1].intent], seq);
    let head = w.s.producer(0).head().unwrap();
    assert!(head.window.is_empty());
    for o in &w.offers {
        assert!(head.opened_notes.contains(&o.nullifiers));
    }
    assert_eq!(w.s.replies[&first].as_ref().unwrap()["waits"], true);
    assert_eq!(w.wait(), 0, "{:?}", w.told);
    assert_eq!(w.told["private orders that met no price"], 2);

    // Hold the observations fixed. Missing data, an older state or another sum cannot retire the buy.
    let id = w.s.ask(PeerId::Producer(0), RpcRequest::GetDeskState);
    let desk = w.s.replies.remove(&id).unwrap().unwrap();
    let first = &w.offers[0];
    assert!(w.unpaid_sum(first, &desk, None).unwrap());
    assert!(!w.unpaid_sum(first, &desk, Some(false)).unwrap());
    let mut partial = desk.clone();
    partial["openedNotes"] = serde_json::json!([]);
    assert!(!w.unpaid_sum(first, &partial, None).unwrap());
    partial["openedNotes"] = serde_json::json!([hex::encode(first.nullifiers[0])]);
    assert!(!w.unpaid_sum(first, &partial, None).unwrap());
    partial["openedNotes"] = serde_json::json!([hex::encode(first.nullifiers[0]), hex::encode(w.offers[1].nullifiers[1]),
        hex::encode(w.offers[1].nullifiers[0]), hex::encode(first.nullifiers[1])]);
    assert!(!w.unpaid_sum(first, &partial, None).unwrap());
    let mut stale = desk.clone();
    stale["batches"] = seq.to_string().into();
    assert!(!w.unpaid_sum(first, &stale, None).unwrap());
    w.summed.insert(first.nullifiers[1], seq + 1);
    assert!(!w.unpaid_sum(first, &desk, None).unwrap());
    w.summed.insert(first.nullifiers[1], seq);
    // If the other order had been a seller, this same unpaid result must fail the storm.
    w.offers[1].sell = true;
    assert!(w.unpaid_sum(&w.offers[0], &desk, None).unwrap_err().contains("it is not paid"));
}

/// A batch with a sum of private orders is in every chain and not locked, since the quorum is cut. Then a producer loses its stake for two blocks of a slot, and by the weights that are left the seats of Flow do
/// not open for every quorum: no member votes for that batch. When the quorum is back the number has to go to another batch at once.
fn a_conviction_under_an_unlocked_sum<const TWO_GEAR: bool>() {
    let buy = |user| Step::Order { user, sell: false, lasts: 0 };
    let of = Scenario {
        seed: 28, kind: Kind::Seats, corrupt: 0, wrong: vec![],
        drift: Kind::Seats.nodes().into_iter().map(|p| (p, 0)).collect(),
        storm: 0, steps: vec![(0, buy(0))], ends: false, proved: false,
    };
    let mut w: Storm<TWO_GEAR> = Storm::begin(&of, &Made::default());
    let advance = |w: &mut Storm<TWO_GEAR>, what: &str, most: u64, until: &dyn Fn(&Storm<TWO_GEAR>) -> bool| {
        let end = w.now() + most;
        while !until(w) {
            assert!(w.now() < end, "{what}: not in {most} ms; L1 is at {}, {:?}", w.s.settled(), w.s.producer(0).status());
            w.pass(TICK);
            w.looks();
        }
    };
    advance(&mut w, "two people have notes", 120_000, &|w| w.people[..2].iter().all(|p| !p.0.notes.is_empty()) && w.s.agree());
    // 350 of the 1,000 cannot vote.
    w.s.apart.extend([PeerId::Committee(0), PeerId::Committee(2)]);
    w.does(&buy(0));
    w.does(&buy(1));
    let sum = |w: &Storm<TWO_GEAR>, p: u32| {
        let k = w.s.producer(p).chain().unwrap();
        let b = k.block(k.locked())?;
        let body = w.s.live().find_map(|(_, n)| n.body(&b.batch))?;
        PublicPart::from_bytes(&body.public).unwrap().flow_items.len().ge(&2).then_some((b.seq, b.batch))
    };
    advance(&mut w, "an unlocked batch with a sum in every chain", 120_000, &|w| (0..7).all(|p| sum(w, p).is_some() && sum(w, p) == sum(w, 0)));
    let (number, batch) = sum(&w, 0).unwrap();
    let total = |w: &Storm<TWO_GEAR>, p| w.s.producer(p).chain().unwrap().weights(0).unwrap().total;
    let before = total(&w, 0);
    w.s.doubles = Some(load_ed25519_signing_key(w.s.made.keys_dir.join("producer-1.key")).unwrap());
    advance(&mut w, "the producer that signed two blocks has lost its stake", 240_000, &|w| (0..7).all(|p| total(w, p) < before));
    w.s.doubles = None;
    assert!(w.s.live().filter_map(|(_, n)| n.chain()).all(|k| k.locked() == number), "the batch was locked while the quorum was cut");
    let said = w.s.alerts.len();
    w.s.apart.clear();
    // The orders of the sum are refused now, and two gears make no block that nobody asks for.
    w.pay(AFTER, false);
    advance(&mut w, "the network goes on without the sum", 30_000, &|w| w.s.settled() > number && w.s.agree());
    assert!(w.s.alerts[said..].iter().all(|a| a.1 != "batch_not_voted"), "a chain has a batch that no member votes for: {:?}", &w.s.alerts[said..]);
    assert!(w.s.producer(0).chain().unwrap().block(number).is_none_or(|b| b.batch != batch), "the sum was locked by weights that do not open it");
    check_chain(&w.s);
}

#[test]
fn a_conviction_takes_an_unlocked_sum_off_the_chain() {
    a_conviction_under_an_unlocked_sum::<false>();
}

#[test]
fn a_conviction_takes_an_unlocked_sum_off_the_two_gear_chain() {
    a_conviction_under_an_unlocked_sum::<true>();
}
