// SPDX-License-Identifier: AGPL-3.0-or-later
//! What happens to a network that nobody wrote a script for: a list of timed steps, drawn from a seed. Users pay, trade and seal orders while nodes go down, are cut off, have clocks of their own and see
//! L1 late. Then the network is left alone, and has to have done what it owes.
//!
//! A [`Scenario`] is a value: it is printed when it fails, its seed makes it again for as long as this file draws what it draws today, and [`shrink`] leaves the steps out that a failure does not need.
//! What failed once is kept as it was, whole, in `kept.tsv`. What a step does to a network, and what is asked of the
//! network in the end, is of each kind of network ([`World`]): `storm.rs` beside this file for the sequencer and its committee, `../samasika/storm.rs` for the producers.
//!
//!     CHAOS_SEED=17                  that scenario alone, with what it is
//!     CHAOS_SEED=17 CHAOS_SHRINK=1   and the fewest of its steps that still fail
//!     CHAOS_SCENARIO=a.json          the scenario in that file, as a failure prints it
//!     CHAOS_SEEDS=1000..3000         a sweep (the test `sweep`, which is ignored); CHAOS_THREADS says how many at once

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::io::Write as _;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;
use panzk_zkvm::solana_squared::flow_curve::{FLOW_RANK, FlowBatchAggregate, FlowBatchShare, FlowSeatSecret};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use solana_squared_node::book::DeskState;
use solana_squared_node::core::{MAY_HAVE_RUN, NodeCore};
use solana_squared_node::l1::L1VaultSnapshot;
use solana_squared_node::wal::Wal;
use solana_squared_node::slots::{Given, encode_opens};
use solana_squared_node::wire::{PeerId, WireMsg, decode_blind_batch};

/// Milliseconds between two looks at the network.
pub const TICK: u64 = 50;

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn percent(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
    fn between(&mut self, from: u64, to: u64) -> u64 {
        from + self.below(to - from)
    }
    fn one<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len() as u64) as usize]
    }
}

// --- What a node saved, it can read ---

/// The states that were read again, by the nodes that had them: the number of the next batch, and what the state was made by.
#[derive(Default)]
pub struct ReadAgain(BTreeMap<PeerId, (u64, [u8; 50])>);

impl ReadAgain {
    /// Every node that starts from a new state could start from it again. A batch settles by its script, and only a node that restarts, or one that takes a state whole, reads a state from its bytes: one
    /// that every node makes and none reads stops the network at its next restart, and nothing else shows it. How many were read.
    pub fn look<'a>(&mut self, nodes: impl Iterator<Item = (PeerId, &'a NodeCore)>) -> u64 {
        let mut read = 0;
        for (p, n) in nodes {
            let Some(s) = n.head().filter(|s| self.0.get(&p) != Some(&(s.seq, s.made))) else { continue };
            let bytes = s.to_bytes();
            match DeskState::from_bytes(n.env(), &bytes) {
                Err(e) => panic!("{p:?} cannot read its own state before batch {}: {e}", s.seq),
                Ok(again) => assert!(again.to_bytes() == bytes, "{p:?} reads another state before batch {} than it has", s.seq),
            }
            self.0.insert(p, (s.seq, s.made));
            read += 1;
        }
        read
    }
}

// --- What there is to draw ---

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    /// A sequencer with four members, of whom one may cheat.
    Four,
    /// With seven, of whom two may.
    Seven,
    /// With seven, who hand over after six batches: what two of them give after that has no proof, and the others find it out by what opens.
    SevenHandOver,
    /// With four, who hand over after three batches and then after every four.
    HandsOver,
    /// With four, and an operator who settles little for nothing.
    Purse,
    /// Five producers with unequal stakes.
    Producers,
    /// Seven seats with unequal stakes, of which none has a third.
    Seats,
    /// (Kept scenarios alone.) Five producers with the stakes of the public network: the first three are a quorum of the stake, and three of five heads.
    Public,
}

impl Kind {
    pub fn members(self) -> u32 {
        match self {
            Kind::Four | Kind::HandsOver | Kind::Purse => 4,
            Kind::Seven | Kind::SevenHandOver => 7,
            Kind::Producers | Kind::Seats | Kind::Public => self.stakes().len() as u32,
        }
    }

    /// How many members may fail in any way with the network going on: one of four, two of seven. Among stakers it is by their stake.
    pub fn bears(self) -> u32 {
        (self.members() - 1) / 3
    }

    /// Slots of the vault's lease, which is its window too. Of two kinds it is shorter than some are away, so that a prover settles what a sequencer does not; of the others longer.
    pub fn lease(self) -> u64 {
        if matches!(self, Kind::HandsOver | Kind::Purse) { 100 } else { 1_000 }
    }

    /// Of those who make the batches where they are many, in least bonds.
    pub fn stakes(self) -> &'static [u64] {
        match self {
            Kind::Producers => &[400, 250, 200, 100, 50],
            Kind::Seats => &[310, 210, 140, 120, 90, 70, 60],
            Kind::Public => &[30, 25, 20, 15, 10],
            _ => &[],
        }
    }

    pub fn family(self) -> Family {
        if self.stakes().is_empty() { Family::Committee } else { Family::Producers }
    }

    pub fn nodes(self) -> Vec<PeerId> {
        let members = (0..self.members()).map(PeerId::Committee);
        let (makers, provers): (Vec<_>, _) = if self.family() == Family::Producers { ((0..self.members()).map(PeerId::Producer).collect(), 1) } else { (vec![PeerId::Sequencer], 2) };
        members.chain(makers).chain((0..provers).map(PeerId::Prover)).chain([PeerId::Watchtower(0), PeerId::LightClient(0)]).collect()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    Committee,
    Producers,
}

/// Users go by a number, of which each world makes one of those it has for that.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Step {
    /// Lamports out to L1.
    Pay(u64),
    /// The same, signed for a slot of the ledger that is over.
    Stale(u64),
    /// Something that was sent before, once more.
    Again(u64),
    Trade { user: u64, sell: bool },
    /// Reserve a ticket, get its keys, and seal an order to it: as far as the network lets one.
    Blind(u64),
    /// A payment in an envelope under a ticket that opens once: the one that the user has, or one that it asks for now.
    Envelope(u64),
    /// (Kept scenarios of producers alone.) A user takes a ticket for the envelope that it seals later.
    Ticket(u64),
    /// An order of the flow curve from private notes, which is in no batch but by a sum of two or more. It is good for `lasts` of the ledger's slots; 0: for longer than any scenario.
    Order {
        user: u64,
        sell: bool,
        #[serde(default)]
        lasts: u64,
    },
    /// So many people offer a private order in the same instant, half of them to buy and half to sell.
    Rush(u64),
    /// (Of [`Scenario::hard`] alone.) Somebody sends the node, or any maker, all that was ever sent to one before: everybody has it, for it is in the batches.
    Everything(Option<PeerId>),
    /// (The same.) A payment that is sent to a member, for its list.
    Listed { user: u64, member: u64 },
    Deposit { user: u64, lamports: u64 },
    /// All of these at once, `after` milliseconds from now, for `ms`.
    Down { who: Vec<PeerId>, torn: bool, after: u64, ms: u64 },
    /// A prover stops for good at the next job that it is given, which it takes with it, and nobody starts it again, also when the storm is over. Among producers, in kept scenarios alone: any node,
    /// and now.
    Gone(PeerId),
    /// One, the next time that it is about to send what the moment `at` is named for. `silent`: it signed that and it is lost.
    /// `with`: who goes down in the same instant, before anything of that has arrived anywhere.
    Dies { who: PeerId, at: u64, silent: bool, torn: bool, ms: u64, with: Vec<PeerId> },
    /// Somebody who has the sequencer's key asks a member that has voted in this round to vote in it for another batch: one now, and one more as soon as it is back from its log.
    Rival(u64),
    /// Nothing gets from the one side to the other.
    Wall { from: Vec<PeerId>, to: Vec<PeerId>, both: bool, ms: u64 },
    /// What is for one of these gets to it `by` milliseconds later than it would: a machine that is busy, or far away. [`ALWAYS`]: also after the storm.
    Slow { who: Vec<PeerId>, by: u64, ms: u64 },
    /// From now on: the longest delay of a message, and how many in a hundred are lost and come twice.
    Net { delay: u64, drop: u64, double: u64 },
    /// From now on, of a hundred transactions of nodes: how many L1 never has, how many land and are not answered, and how many land up to so many slots late.
    L1 { lost: u64, unanswered: u64, late: u64, slots: u64 },
    /// A node sees L1 as it was so many slots ago.
    Behind { who: PeerId, slots: u64 },
    /// None of these gives anything that opens a locked batch, for `ms`: more of them than the network bears stop it at that batch, and nothing of the number after it is locked until they give.
    Keeps { who: Vec<PeerId>, ms: u64 },
    /// From now on a node takes a millisecond for so many bytes of what it is sent, one message after another: it checks what it reads, and has one queue. 0: no time at all.
    Reads(u64),
}

/// What a node does that is not the protocol's, for as long as a scenario lasts. Its node is an honest one, and what that sends is bent or lost on its way out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Wrong {
    /// A member votes, and gives nothing after that: nothing that opens a locked batch, and no signature of a header.
    Silent,
    /// A member gives nothing that opens a locked batch, and all else as it should.
    Withholds,
    /// A member gives a share of another sum and other keys than its own, and signs that it does.
    Bends,
    /// A maker whose proposals reach all members but one, another one each time.
    ShowsSome,
    /// A sequencer that shows the members a quorum's prevotes, or the lock of the batch before, as the lock of the batch that it proposes, to read what is sealed in it before it is locked.
    AsksEarly,
    /// A producer that takes nobody's orders and actions but those that are sent to it alone, so that they are in none of its blocks.
    LeavesOut,
    /// A producer that asks for votes for each of its blocks in a round far ahead as well.
    Jumps,
    /// A producer that signs another block for each slot it wins.
    TwoBlocks,
    /// A staker that signs another statement for each number it signs, and sends that one to half of the others.
    TwoStatements,
}

/// What somebody has who gives something else than its node does: the member's key, its share of the flow key, and the batches whose lock it was shown.
pub struct Hands {
    pub key: SigningKey,
    pub flow: Vec<FlowSeatSecret>,
    pub shown: BTreeMap<u64, BlindBatch>,
}

impl Hands {
    pub fn new(key: SigningKey, flow: Option<Vec<u8>>) -> Self {
        let flow = flow.map(|b| solana_squared_node::flow_member::decode(&zeroize::Zeroizing::new(b)).unwrap()).unwrap_or_default();
        Hands { key, flow, shown: BTreeMap::new() }
    }

    /// Something is sent to it.
    pub fn hears(&mut self, msg: &WireMsg) {
        if let WireMsg::RequestTicketRelease { batch_wire_hex, .. } = msg {
            let b = decode_blind_batch(&hex::decode(batch_wire_hex).unwrap()).unwrap();
            self.shown.insert(b.lane.seq, b);
        }
    }

    /// The answer to a lock with another share and other keys in it. Its signatures are the member's, so whoever gets it cannot tell by those.
    fn bends(&self, msg: WireMsg) -> WireMsg {
        let WireMsg::TicketReleaseReply { member, seq, round, release_wire_hex, slot_key_hex, flow_share_hex, flow_proof_hex, tickets_hex, seal_vote_hex, .. } = msg else { unreachable!() };
        // The byte in the middle is another: what it is of is as long as before.
        let bent = |h: String| {
            let mut b = hex::decode(&h).unwrap();
            let at = b.len() / 2;
            b.get_mut(at).into_iter().for_each(|x| *x ^= 4);
            b
        };
        let share = flow_share_hex.map(|h| {
            let mut rows = hex::decode(&h).unwrap();
            assert_eq!(rows.len(), self.flow.len() * FlowBatchShare::WIRE_BYTES);
            // Keep a valid prefix and bend only this member's final seat.
            let last = rows.last_chunk_mut::<{ FlowBatchShare::WIRE_BYTES }>().unwrap();
            let was = FlowBatchShare::from_bytes(last).unwrap();
            let mut sum = FlowBatchAggregate { venue_id: was.venue_id, order_count: 2, u_sum: [was.d_share; FLOW_RANK], w_sum: was.d_share };
            sum.u_sum[0][0] = [1, 1];
            let secret = self.flow.last().expect("a member with a share");
            assert_eq!(secret.seat, was.seat);
            last.copy_from_slice(&secret.partial_decrypt(&sum, seq).unwrap().to_bytes());
            rows
        });
        let (release, slots, tickets) = (release_wire_hex.map(bent), slot_key_hex.map(bent), tickets_hex.map(bent));
        let given = Given::sign(&self.key, &self.shown[&seq], member, release, slots, encode_opens(share.as_deref(), tickets.as_deref()));
        WireMsg::TicketReleaseReply {
            member, seq, round, flow_proof_hex, seal_vote_hex, signature_hex: Some(hex::encode(given.signature)), release_wire_hex: given.release.map(hex::encode), slot_key_hex: given.slot_keys.map(hex::encode),
            flow_share_hex: share.map(hex::encode), tickets_hex: tickets.map(hex::encode),
        }
    }
}

impl Wrong {
    /// What a message of somebody who is so becomes on its way to `to`, in a network of `members`. `None`: it is never sent.
    pub fn sends(self, by: Option<&Hands>, to: PeerId, members: u32, msg: WireMsg) -> Option<WireMsg> {
        use WireMsg::{HeaderSignatureReply, ProposeBlind, ProposeBlock, TicketReleaseReply};
        match (self, msg) {
            (Wrong::Silent, TicketReleaseReply { .. } | HeaderSignatureReply { .. }) | (Wrong::Withholds, TicketReleaseReply { .. }) => None,
            (Wrong::Bends, m @ TicketReleaseReply { .. }) => Some(by.expect("whose hands").bends(m)),
            (Wrong::ShowsSome, m @ (ProposeBlind { .. } | ProposeBlock { .. })) => {
                // By what it begins with, which is its number and its round: every member is left out of some.
                let said = serde_json::to_vec(&m).unwrap();
                let out = u32::from(blake3::hash(&said[..said.len().min(160)]).as_bytes()[0]) % members;
                Some(m).filter(|_| to != PeerId::Committee(out))
            }
            (_, m) => Some(m),
        }
    }

    /// Whether somebody who is so reads `msg` at all.
    pub fn reads(self, msg: &WireMsg) -> bool {
        self != Wrong::LeavesOut || !matches!(msg, WireMsg::GossipAction { .. })
    }
}

#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct Scenario {
    pub seed: u64,
    pub kind: Kind,
    /// How many members cheat: the last ones.
    pub corrupt: u32,
    /// Who else does not follow the protocol, and how.
    #[serde(default)]
    pub wrong: Vec<(PeerId, Wrong)>,
    /// By how many thousandths each node's clock is fast.
    pub drift: Vec<(PeerId, i64)>,
    /// How long it goes on, before the network is left alone.
    pub storm: u64,
    pub steps: Vec<(u64, Step)>,
    /// (Kept scenarios alone: none is drawn so.) When the storm is over more members than the network bears are gone for good. No batch comes any more, the vault is frozen when its time is over, and everybody leaves by their own keys.
    #[serde(default)]
    pub ends: bool,
    /// (None is drawn so.) L1 settles by proofs in the room that `keygen` gives a vault, where a member that makes a batch again has to write the words that its maker proves. Each proof takes seconds.
    #[serde(default)]
    pub proved: bool,
}

impl fmt::Display for Scenario {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "seed {}: {:?}, {} cheat, {} ms, {} steps", self.seed, self.kind, self.corrupt, self.storm, self.steps.len())?;
        if self.proved {
            writeln!(f, "  settled by proofs")?;
        }
        if self.ends {
            writeln!(f, "  then the committee is gone for good, and everybody leaves")?;
        }
        if !self.wrong.is_empty() {
            writeln!(f, "  not as the protocol says: {:?}", self.wrong)?;
        }
        let fast: Vec<_> = self.drift.iter().filter(|d| d.1 != 0).map(|(p, d)| format!("{p:?} {d:+}")).collect();
        if !fast.is_empty() {
            writeln!(f, "  clocks, in thousandths: {}", fast.join(", "))?;
        }
        self.steps.iter().try_for_each(|(at, s)| writeln!(f, "  {at:>7} {s:?}"))
    }
}

/// For how long somebody is slow who is so for good.
pub const ALWAYS: u64 = 1 << 40;

/// Milliseconds that a node is away: less than a round, some rounds, or longer than the lease of 100 slots.
fn away(r: &mut Rng) -> u64 {
    match r.below(10) {
        0..4 => r.between(50, 1_400),
        4..9 => r.between(1_500, 9_000),
        _ => r.between(40_000, 60_000),
    }
}

fn some_of(r: &mut Rng, all: &[PeerId], percent: u64) -> Vec<PeerId> {
    let first = r.one(all);
    all.iter().copied().filter(|p| *p == first || r.percent(percent)).collect()
}

impl Scenario {
    pub fn draw(seed: u64, family: Family) -> Self {
        // Each kind of step is drawn by itself, so that a new kind leaves the others as they are.
        let of = |what: &str| Rng(u64::from_le_bytes(blake3::hash(format!("{seed} {what}").as_bytes()).as_bytes()[..8].try_into().unwrap()));
        let r = &mut of("network");
        let kind = match (family, r.below(20)) {
            (Family::Producers, 0..14) => Kind::Producers,
            (Family::Producers, _) => Kind::Seats,
            (_, 0..9) => Kind::Four,
            (_, 9) => Kind::Seven,
            (_, 10) => Kind::SevenHandOver,
            (_, 11..16) => Kind::HandsOver,
            _ => Kind::Purse,
        };
        let all = kind.nodes();
        let corrupt = match kind {
            Kind::Four | Kind::Purse => u32::from(r.percent(35)),
            Kind::Seven => r.below(3) as u32,
            _ => 0,
        };
        let most = r.one(&[0, 1, 20, 200]);
        let drift = all.iter().map(|p| (*p, r.below(2 * most + 1) as i64 - most as i64)).collect();
        let wrong = Self::wrong(&mut of("who does not follow the protocol"), kind, corrupt);
        // Now and then somebody is away for more batches than anybody keeps with their proofs.
        let far = matches!(kind, Kind::Four | Kind::Producers) && r.below(24) == 0;
        let storm = if far { 200_000 } else if r.below(10) == 0 { r.between(60_000, 110_000) } else { r.between(12_000, 40_000) };
        // How many of something there are, of `most` a minute. Each kind of thing has its own rate, so that some storms are of one kind and some networks are left in peace.
        let often = |r: &mut Rng, most: u64| {
            let rate = r.one(&[0, most, 3 * most, 8 * most]);
            (0..(rate * storm).div_ceil(480_000)).map(|_| r.below(storm)).collect::<Vec<_>>()
        };
        let mut steps: Vec<(u64, Step)> = vec![];
        for _ in 0..3 {
            steps.push((r.below(storm), Step::Pay(r.next() >> 32)));
        }
        if far {
            steps.extend((0..storm / 1_500).map(|n| (n * 1_500, Step::Pay(n))));
            steps.push((3_000, Step::Down { who: some_of(r, &[all[0], PeerId::LightClient(0), PeerId::Prover(0)], 40), torn: r.percent(50), after: 0, ms: storm - 6_000 }));
        }
        let user = |r: &mut Rng| r.next() >> 32;
        let r = &mut of("payments");
        for at in often(r, 60) {
            steps.push((at, Step::Pay(user(r))));
        }
        let r = &mut of("stale");
        for at in often(r, 10) {
            steps.push((at, Step::Stale(user(r))));
        }
        let r = &mut of("again");
        for at in often(r, 12) {
            steps.push((at, Step::Again(user(r))));
        }
        let r = &mut of("trades");
        for at in often(r, 12) {
            steps.push((at, Step::Trade { user: user(r), sell: r.percent(50) }));
        }
        let r = &mut of("sealed orders");
        for at in often(r, 15) {
            steps.push((at, Step::Blind(user(r))));
        }
        let r = &mut of("envelopes");
        for at in often(r, 12) {
            steps.push((at, Step::Envelope(user(r))));
        }
        let r = &mut of("private orders");
        let mut at = often(r, 16);
        at.sort_unstable();
        // One and then the other side, so that most of them meet somebody.
        // Some are good for less than a storm takes: one that waits alone expires, and its note is its owner's as before.
        let life = &mut of("how long an order is good");
        for (n, at) in at.into_iter().enumerate() {
            let lasts = if life.percent(25) { life.between(150, 600) } else { 0 };
            steps.push((at, Step::Order { user: n as u64, sell: (n % 2 == 1) != r.percent(10), lasts }));
        }
        // Their proofs are megabytes and take seconds to make, so one storm in seven has such.
        let r = &mut of("many orders at once");
        if r.percent(15) {
            steps.push((storm / 4 + r.below(storm / 2), Step::Rush(r.one(&[8, 8, 16]))));
        }
        let r = &mut of("reading");
        steps.push((0, Step::Reads(r.one(&[0, 0, 4_000, 10_000, 40_000]))));
        let r = &mut of("deposits");
        for at in often(r, 12) {
            steps.push((at, Step::Deposit { user: user(r), lamports: r.one(&[1, 1_000, 1_000_000_000]) }));
        }
        let r = &mut of("a lamport at a time");
        if r.percent(20) {
            let (u, from, every) = (user(r), r.below(storm / 2), r.between(100, 600));
            steps.extend((0..100).map(|n| (from + n * every, Step::Deposit { user: u, lamports: 1 })).filter(|s| s.0 < storm));
        }
        let r = &mut of("crashes");
        for at in often(r, 12) {
            let who = match r.below(20) {
                0..13 => vec![r.one(&all)],
                13..18 => some_of(r, &all, 30),
                _ => all.clone(),
            };
            steps.push((at, Step::Down { who, torn: r.percent(50), after: r.below(TICK), ms: away(r) }));
        }
        if family == Family::Committee {
            let r = &mut of("crashes in a message");
            for at in often(r, 10) {
                // A batch that is published and settled is the one that is worst to lose.
                let at_moment = r.one(&[0, 1, 2, 3, 4, 5, 6, 6, 6]);
                let with = match r.below(10) {
                    0..5 => vec![],
                    5..7 => some_of(r, &all, 40),
                    _ => all.clone(),
                };
                let who = if matches!(at_moment, 0 | 4 | 6) { PeerId::Sequencer } else { PeerId::Committee(r.below(u64::from(kind.members())) as u32) };
                steps.push((at, Step::Dies { who, at: at_moment, silent: r.percent(50), torn: r.percent(50), ms: away(r), with }));
            }
        }
        if family == Family::Committee {
            let r = &mut of("a prover that is gone");
            if r.percent(20) {
                steps.push((r.below(storm), Step::Gone(PeerId::Prover(r.below(2) as u32))));
            }
            let r = &mut of("rivals");
            for at in often(r, 40) {
                steps.push((at, Step::Rival(r.next() >> 32)));
            }
        }
        let r = &mut of("walls");
        for at in often(r, 6) {
            let from = some_of(r, &all, 35);
            // Most often the others: a network in two parts.
            let to = if r.percent(70) { all.iter().copied().filter(|p| !from.contains(p)).collect() } else { some_of(r, &all, 35) };
            steps.push((at, Step::Wall { from, to, both: r.percent(70), ms: away(r) }));
        }
        let r = &mut of("slowness");
        let members: Vec<PeerId> = (0..kind.members()).map(PeerId::Committee).collect();
        for at in often(r, 4) {
            // A round here is 1,500 ms.
            let who = match r.below(4) {
                0 => vec![r.one(&all)],
                1 => some_of(r, &members, 50),
                _ => members.clone(),
            };
            let ms = if r.percent(30) { ALWAYS } else { away(r) };
            steps.push((at, Step::Slow { who, by: r.one(&[200, 700, 1_600, 2_500, 5_000]), ms }));
        }
        let r = &mut of("levels");
        for at in often(r, 6) {
            let level = [(20, 0, 0), (150, 8, 15), (400, 20, 20), (1_500, 5, 5), (100, 45, 0)];
            let (delay, drop, double) = r.one(&level);
            steps.push((at, Step::Net { delay, drop, double }));
        }
        // One more than the network bears.
        let r = &mut of("members that keep what opens a batch");
        for at in often(r, 3) {
            let first = r.below(u64::from(kind.members())) as u32;
            let who = (0..=kind.bears()).map(|i| PeerId::Committee((first + i) % kind.members())).collect();
            steps.push((at, Step::Keeps { who, ms: r.between(1_500, 12_000) }));
        }
        let r = &mut of("L1");
        for at in often(r, 5) {
            let (lost, unanswered, late, slots) = r.one(&[(0, 0, 0, 1), (30, 0, 0, 1), (0, 50, 0, 1), (10, 20, 50, 30), (60, 0, 20, 8)]);
            steps.push((at, Step::L1 { lost, unanswered, late, slots }));
        }
        let r = &mut of("views of L1");
        for at in often(r, 8) {
            steps.push((at, Step::Behind { who: r.one(&all), slots: r.one(&[0, 1, 3, 10, 40]) }));
        }
        steps.sort_by_key(|s| s.0);
        Scenario { seed, kind, corrupt, wrong, drift, storm, steps, ends: false, proved: false }
    }

    /// Rollouts with a member that is late, people who ask for tickets and send envelopes, orders and old messages at each, and somebody who is away for more batches than anybody keeps.
    pub fn hard(seed: u64) -> Self {
        let of = |what: &str| Rng(u64::from_le_bytes(blake3::hash(format!("hard {seed} {what}").as_bytes()).as_bytes()[..8].try_into().unwrap()));
        let r = &mut of("network");
        let kind = r.one(&[Kind::Public, Kind::Public, Kind::Public, Kind::Producers, Kind::Seats]);
        let (all, n) = (kind.nodes(), kind.members());
        let most = r.one(&[0, 1, 20, 200]);
        let drift = all.iter().map(|p| (*p, r.below(2 * most + 1) as i64 - most as i64)).collect();
        let wrong = if r.percent(40) { Self::wrong(&mut of("wrong"), kind, 0) } else { vec![] };
        let far = r.percent(35);
        let storm = if far { r.between(260_000, 330_000) } else { r.between(40_000, 100_000) };
        let mut steps: Vec<(u64, Step)> = vec![(0, Step::Reads(r.one(&[0, 0, 4_000, 10_000])))];
        let makers: Vec<PeerId> = (0..n).map(PeerId::Producer).collect();
        if r.percent(50) {
            steps.push((1_000, Step::Slow { who: makers.clone(), by: r.one(&[500, 1_000, 2_000]), ms: storm }));
        }
        let user = |r: &mut Rng| r.next() >> 32;
        let mut away = vec![];
        if far {
            let i = r.below(u64::from(n)) as u32;
            away.push(PeerId::Producer(i));
            // Its seat too, where the others are a quorum.
            if r.percent(40) && 3 * kind.stakes()[i as usize] < kind.stakes().iter().sum::<u64>() {
                away.push(PeerId::Committee(i));
            }
            let back = storm - r.between(15_000, 30_000);
            steps.push((9_000, Step::Down { who: away.clone(), torn: r.percent(50), after: 0, ms: back - 9_000 }));
            steps.extend((0..100).map(|k| (10_000 + k * (back - 12_000) / 100, Step::Deposit { user: k, lamports: 1_000 })));
            for k in 0..4 {
                steps.push((back + 100 + k * r.between(200, 3_000), Step::Everything(Some(away[0]))));
            }
        }
        let every = if far { 60_000 } else { r.between(9_000, 20_000) };
        let mut at = r.between(4_000, 9_000);
        while at + 5_000 < storm {
            let up: Vec<PeerId> = all.iter().copied().filter(|p| !away.contains(p)).collect();
            let ms = r.between(300, 2_500);
            match r.below(4) {
                // One after another, as `rollout` does it.
                0 => {
                    let gap = r.between(200, 4_000);
                    for (k, p) in up.iter().enumerate() {
                        steps.push((at + k as u64 * gap, Step::Down { who: vec![*p], torn: r.percent(20), after: 0, ms }));
                    }
                }
                // All at once, and some of them later than the others.
                w => {
                    let late: Vec<PeerId> = (0..w.min(2)).map(|_| r.one(&up)).collect();
                    let (b, a): (Vec<_>, Vec<_>) = up.iter().copied().partition(|p| late.contains(p));
                    steps.push((at, Step::Down { who: a, torn: r.percent(20), after: 0, ms }));
                    steps.push((at, Step::Down { who: b, torn: r.percent(20), after: 0, ms: ms + r.between(500, 6_000) }));
                }
            }
            let from = at + ms.saturating_sub(300);
            for u in 0..r.below(5) {
                steps.push((from + 350 + r.below(3_000), if r.percent(75) { Step::Envelope(u) } else { Step::Ticket(u) }));
            }
            if r.percent(60) {
                let (a, b) = (r.below(4), r.below(4_000));
                for k in 0..2 {
                    let lasts = if r.percent(20) { r.between(150, 600) } else { 0 };
                    steps.push((from + 350 + b + k * r.below(3_000), Step::Order { user: a + k, sell: k == 1, lasts }));
                }
            }
            for _ in 0..r.below(4) {
                steps.push((from + r.below(6_000), if r.percent(70) { Step::Pay(user(r)) } else { Step::Again(user(r)) }));
            }
            if r.percent(50) {
                steps.push((from + r.below(5_000), Step::Everything(None)));
            }
            for _ in 0..r.below(3) {
                steps.push((at + r.below(ms + 1_500), Step::Listed { user: user(r), member: user(r) }));
            }
            at += every + r.below(every);
        }
        // And the weather of another storm.
        if r.percent(40) {
            let weather = Self::draw(seed, Family::Producers).steps.into_iter().filter(|s| matches!(s.1, Step::Wall { .. } | Step::Net { .. } | Step::L1 { .. } | Step::Behind { .. } | Step::Keeps { .. } | Step::Slow { .. }));
            steps.extend(weather.filter(|s| match &s.1 {
                Step::Wall { from, to, .. } => from.iter().chain(to).all(|p| all.contains(p)),
                Step::Keeps { who, .. } | Step::Slow { who, .. } => who.iter().all(|p| all.contains(p)),
                Step::Behind { who, .. } => all.contains(who),
                _ => true,
            }));
        }
        if r.percent(12) {
            let i = r.below(u64::from(n)) as u32;
            if 3 * kind.stakes()[i as usize] < kind.stakes().iter().sum::<u64>() && !far && wrong.is_empty() {
                let when = r.below(storm);
                steps.extend([PeerId::Committee(i), PeerId::Producer(i)].map(|p| (when, Step::Gone(p))));
            }
        }
        steps.retain(|s| s.0 < storm);
        steps.sort_by_key(|s| s.0);
        Scenario { seed, kind, corrupt: 0, wrong, drift, storm, steps, ends: false, proved: false }
    }

    /// No more of them than the network bears with those that cheat: one member of four and two of seven, and among stakers less than a third of the stake.
    fn wrong(r: &mut Rng, kind: Kind, corrupt: u32) -> Vec<(PeerId, Wrong)> {
        let mut wrong = vec![];
        if kind.family() == Family::Committee {
            if let Some(w) = r.one(&[None, None, Some(Wrong::ShowsSome), Some(Wrong::AsksEarly)]) {
                wrong.push((PeerId::Sequencer, w));
            }
            for i in corrupt..kind.bears() {
                if r.percent(30) {
                    wrong.push((PeerId::Committee(kind.members() - 1 - i), r.one(&[Wrong::Silent, Wrong::Withholds, Wrong::Bends])));
                }
            }
            return wrong;
        }
        let (stakes, mut held, mut taken) = (kind.stakes(), 0, BTreeSet::new());
        for _ in 0..3 {
            let i = r.below(stakes.len() as u64) as usize;
            let (seat, makes) = (r.one(&[None, Some(Wrong::Silent), Some(Wrong::Withholds), Some(Wrong::Bends)]), r.one(&[None, Some(Wrong::Jumps), Some(Wrong::TwoBlocks), Some(Wrong::TwoStatements), Some(Wrong::ShowsSome), Some(Wrong::LeavesOut)]));
            if r.percent(60) || 3 * (held + stakes[i]) >= stakes.iter().sum::<u64>() || !taken.insert(i) {
                continue;
            }
            held += stakes[i];
            wrong.extend(seat.map(|w| (PeerId::Committee(i as u32), w)));
            wrong.extend(makes.map(|w| (PeerId::Producer(i as u32), w)));
        }
        wrong
    }
}

// --- What becomes of messages, transactions and clocks ---

struct Wall {
    from: BTreeSet<PeerId>,
    to: BTreeSet<PeerId>,
    both: bool,
    until: u64,
}

/// What a scenario does to a network. As it is made nothing is lost, and every node has the simulation's own clock.
#[derive(Default)]
pub struct Weather {
    walls: Vec<Wall>,
    /// Who is slow, by how much, and until when.
    slow: Vec<(BTreeSet<PeerId>, u64, u64)>,
    pub now: u64,
    /// Of a hundred transactions: those that L1 never has, those that nobody is told of, and those that land up to `slots` late.
    lost: u64,
    unanswered: u64,
    late: u64,
    slots: u64,
    /// Who gives nothing that opens a locked batch, and until when.
    keeps: Vec<(BTreeSet<PeerId>, u64)>,
    /// How many slots ago a node sees L1, and L1 as it was in the last slots.
    behind: BTreeMap<PeerId, usize>,
    views: VecDeque<L1VaultSnapshot>,
    /// By how many thousandths each clock is fast. A daemon's begins when it starts.
    pub drift: Option<BTreeMap<PeerId, i64>>,
    /// When each node last started.
    pub born: BTreeMap<PeerId, u64>,
    /// Bytes that a node reads in a millisecond (0: any number), and until when each is at what it was sent before.
    reads: u64,
    busy: BTreeMap<PeerId, u64>,
    /// The orders that each has, which nobody sends it again.
    has: BTreeMap<PeerId, solana_squared_node::net::Receiver>,
}

/// What becomes of one transaction.
pub enum Way {
    Lost,
    /// It lands so many slots from now, and whoever sent it hears of it or not.
    Lands { late: u64, answered: bool },
}

impl Weather {
    const VIEWS: usize = 64;

    /// `false`: the step is not of the weather.
    pub fn takes(&mut self, step: &Step) -> bool {
        match step {
            Step::Wall { from, to, both, ms } => self.walls.push(Wall { from: from.iter().copied().collect(), to: to.iter().copied().collect(), both: *both, until: self.now + ms }),
            Step::Slow { who, by, ms } => self.slow.push((who.iter().copied().collect(), *by, self.now + ms)),
            Step::L1 { lost, unanswered, late, slots } => (self.lost, self.unanswered, self.late, self.slots) = (*lost, *unanswered, *late, *slots),
            Step::Behind { who, slots } => drop(self.behind.insert(*who, *slots as usize)),
            Step::Keeps { who, ms } => self.keeps.push((who.iter().copied().collect(), self.now + ms)),
            Step::Reads(bytes) => self.reads = *bytes,
            _ => return false,
        }
        true
    }

    /// How much later than it would `p` gets what is sent to it now.
    pub fn slowness(&self, p: PeerId) -> u64 {
        self.slow.iter().filter(|s| s.2 > self.now && s.0.contains(&p)).map(|s| s.1).max().unwrap_or(0)
    }

    /// When `to` has read the message `msg` of `from`, of `bytes` as JSON, that reaches it at `at`: as the daemons send it, and after all that it was sent before. A node that starts again reads nothing of before ([`Weather::starts`]).
    pub fn read(&mut self, (from, to): (PeerId, PeerId), at: u64, msg: &WireMsg, bytes: usize) -> u64 {
        if self.reads == 0 {
            return at;
        }
        let bytes = self.has.entry(to).or_default().is_sent(from, msg).unwrap_or(bytes);
        let done = at.max(self.busy.get(&to).copied().unwrap_or(0)) + bytes as u64 / self.reads;
        self.busy.insert(to, done);
        done
    }

    /// Node `p` starts at `now`.
    pub fn starts(&mut self, p: PeerId, now: u64) {
        self.born.insert(p, now);
        self.busy.remove(&p);
        self.has.remove(&p);
    }

    /// The longest that somebody takes for a message of `bytes`.
    pub fn takes_for(&self, bytes: usize) -> u64 {
        if self.reads == 0 { 0 } else { bytes as u64 / self.reads }
    }

    /// Whoever is slower than `most` is not any more: the network does not say that it goes on with such.
    pub fn quickens(&mut self, most: u64) {
        self.slow.retain(|s| s.1 <= most);
    }

    /// By how much the slowest is slow now.
    pub fn slowest(&self) -> u64 {
        self.slow.iter().filter(|s| s.2 > self.now).map(|s| s.1).max().unwrap_or(0)
    }

    /// Nothing is in anybody's way from now on. The clocks stay as they are, and so does who is slow for good and how much a node reads in a second.
    pub fn clears(&mut self) {
        self.slow.retain(|s| s.2 >= ALWAYS);
        self.walls.clear();
        self.keeps.clear();
        self.behind.clear();
        (self.lost, self.unanswered, self.late) = (0, 0, 0);
    }

    /// Whether `p` keeps what opens a locked batch to itself now.
    pub fn keeps(&self, p: PeerId) -> bool {
        self.keeps.iter().any(|k| k.1 > self.now && k.0.contains(&p))
    }

    pub fn parts(&self, from: PeerId, to: PeerId) -> bool {
        self.walls.iter().any(|w| w.until > self.now && (w.from.contains(&from) && w.to.contains(&to) || w.both && w.from.contains(&to) && w.to.contains(&from)))
    }

    /// L1 as it is now. The views before it are one a slot.
    pub fn look(&mut self, l1: L1VaultSnapshot) {
        if self.views.back().is_some_and(|v| v.slot == l1.slot) {
            self.views.pop_back();
        }
        self.views.push_back(l1);
        if self.views.len() > Self::VIEWS {
            self.views.pop_front();
        }
    }

    /// L1 as `p` sees it. `None`: as it is.
    pub fn seen(&self, p: PeerId) -> Option<L1VaultSnapshot> {
        let back = self.behind.get(&p).copied().filter(|b| *b > 0 && !self.views.is_empty())?;
        Some(self.views[self.views.len().saturating_sub(1 + back)].clone())
    }

    pub fn clock(&self, p: PeerId, now: u64) -> u64 {
        let Some(d) = &self.drift else { return now };
        let up = now - self.born[&p];
        up.saturating_add_signed(up as i64 * d[&p] / 1_000)
    }

    /// Nothing is drawn for what cannot be, so that the tests without a scenario have the networks that they had.
    pub fn way(&self, mut below: impl FnMut(u64) -> u64) -> Way {
        let mut of = |percent: u64| percent > 0 && below(100) < percent;
        let (lost, late, answered) = (of(self.lost), of(self.late), !of(self.unanswered));
        if lost { Way::Lost } else { Way::Lands { late: if late { 1 + below(self.slots) } else { 0 }, answered } }
    }

    pub fn is_fair_to_l1(&self) -> bool {
        self.lost + self.unanswered + self.late == 0 && self.behind.values().all(|b| *b == 0)
    }
}

/// A frame whose write a crash cut short, at the end of the log in `dir`: its header, and some of the bytes it promises.
pub fn tear(dir: PathBuf, mut below: impl FnMut(u64) -> u64) {
    let (wal, _) = Wal::open(dir).unwrap();
    let (path, next) = (wal.path().to_path_buf(), wal.next_seq());
    drop(wal);
    let mut frame = [&b"SSQW"[..], &900u32.to_le_bytes(), &next.to_le_bytes()].concat();
    frame.extend((0..8 + below(800)).map(|i| (i * 7) as u8));
    let cut = 1 + below(frame.len() as u64 - 1) as usize;
    if cut % 2 == 0 {
        // The file has its new length, and zeros for what did not arrive.
        frame[cut..].fill(0);
    } else {
        frame.truncate(cut);
    }
    std::fs::OpenOptions::new().append(true).open(path).unwrap().write_all(&frame).unwrap();
}

/// Whether the vault takes no batch any more, for good: `inbox` entries are taken in after the first batch that it has not settled, and one behind them has waited for longer than its window. That batch is
/// locked, so nobody can make another in its place, and no storm in which L1 is out of reach for a window has another end (`docs/guide/operating.md`).
pub fn is_over(l1: &L1VaultSnapshot, inbox: Option<u64>) -> bool {
    inbox.is_some_and(|n| l1.asks(l1.slot) > n)
}

// --- What users did ---

/// Lamports of the smallest payment. A user's payment number `n` is of this times 2^n, so what an account has spent and its nonce say which of them ran, and that each did once.
pub const UNIT: u64 = 1_000;
/// How many payments a user makes at the most.
pub const MOST: usize = 24;

/// What a user knows of something it sent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Came {
    /// There is a receipt.
    Ran,
    /// Every time that it was sent the answer was no.
    Refused,
    /// A node went down with it, or says that it does not know.
    Open,
}

impl Came {
    pub fn of(answers: &[Option<&Result<Value, String>>]) -> Came {
        if answers.iter().any(|r| matches!(r, Some(Ok(_)))) {
            Came::Ran
        } else if answers.iter().all(|r| matches!(r, Some(Err(e)) if !e.starts_with(MAY_HAVE_RUN))) {
            Came::Refused
        } else {
            Came::Open
        }
    }
}

/// The numbers of the payments of `user` that ran, by what its account says: `spent` lamports in `nonce` updates.
pub fn ran(user: usize, nonce: u64, spent: u64) -> BTreeSet<usize> {
    assert!(spent % UNIT == 0 && u64::from((spent / UNIT).count_ones()) == nonce, "user {user} has spent {spent} lamports in {nonce} updates: something ran twice, or in part");
    (0..64).filter(|n| (spent / UNIT) >> n & 1 == 1).collect()
}

/// A sealed order that somebody sent: what came of it, its number among the payments, and what it costs its payer when it runs or does nothing.
pub struct Sealed {
    pub came: Came,
    pub number: usize,
    pub fees: Vec<u64>,
}

/// How many of a user's sealed orders ran. Each is in no batch, or pays a fee, or pays the first and runs, and the account says no other.
pub fn orders(user: usize, nonce: u64, spent: u64, all: &[Sealed]) -> u64 {
    let mut could = BTreeSet::from([(0u64, 0u64, 0u64)]);
    for o in all {
        let (idle, runs) = (o.came != Came::Ran, o.came != Came::Refused);
        let mut ways = vec![];
        ways.extend(idle.then_some((0, 0, 0)));
        ways.extend(o.fees.iter().filter(|_| idle).map(|f| (1, *f, 0)));
        ways.extend(runs.then_some((2, o.fees[0] + (UNIT << o.number), 1)));
        could = could.iter().flat_map(|c| ways.iter().map(|w| (c.0 + w.0, c.1 + w.1, c.2 + w.2)).collect::<Vec<_>>()).collect();
    }
    could.iter().find(|c| (c.0, c.1) == (nonce, spent)).unwrap_or_else(|| panic!("user {user} has spent {spent} lamports in {nonce} updates, and its orders make {could:?}")).2
}

/// Every receipt that a user got: the batch that it names, when it came, and whether L1 and every node that shows the ledger have that batch.
#[derive(Default)]
pub struct Receipts {
    given: BTreeMap<u64, (u64, u64)>,
    open: BTreeSet<u64>,
}

impl Receipts {
    pub fn note(&mut self, id: u64, answer: &Result<Value, String>, now: u64) {
        if let (Ok(v), false) = (answer, self.given.contains_key(&id))
            && let Some(seq) = v["seq"].as_u64().filter(|_| v["preconf_digest_hex"].is_string())
        {
            self.given.insert(id, (seq, now));
            self.open.insert(id);
        }
    }

    /// Every batch before `everywhere` is on L1 and at every node. The network has been in peace since `calm`, and each receipt is good `most` milliseconds after that, or after it was given: `most` of its batch.
    pub fn hold(&mut self, now: u64, calm: Option<u64>, everywhere: u64, slot: u64, most: impl Fn(u64) -> u64, told: &mut Told) {
        for id in self.open.clone() {
            let (seq, at) = self.given[&id];
            let since = at.max(calm.unwrap_or(at));
            if seq < everywhere {
                self.open.remove(&id);
                let name = match (calm.is_none(), (now - since) / slot) {
                    (true, _) => "receipts good in the storm",
                    (_, 0..5) => "receipts good within 5 slots of calm",
                    (_, 5..15) => "within 15 slots",
                    (_, 15..50) => "within 50 slots",
                    (_, 50..100) => "within 100 slots",
                    _ => "later than 100 slots",
                };
                *told.entry(name).or_default() += 1;
            } else if calm.is_some() {
                assert!(now <= since + most(seq), "a receipt of batch {seq} is not good {} slots after the calm or after it was given, and that is due in {}: everybody has {everywhere} batches", (now - since) / slot, most(seq) / slot);
            }
        }
    }
}

// --- Running them ---

/// What was done, by its name and how often.
pub type Told = BTreeMap<&'static str, u64>;

/// A network that a scenario happens to. Whatever is wrong with it is a panic that says what.
pub trait World: Sized {
    /// Keys and configurations, which take longer to make than most scenarios: those of one run share them, and they go with it.
    type Made: Default + Sync;
    fn begin(s: &Scenario, made: &Self::Made) -> Self;
    fn now(&self) -> u64;
    fn pass(&mut self, ms: u64);
    fn does(&mut self, step: &Step);
    /// After every tick: its users go on with what takes several steps, and what holds at any time is looked at.
    fn watch(&mut self);
    /// Leave the network in peace, wait until it has done what it owes, and see what became of everything.
    fn judge(self) -> Told;
}

fn run<W: World>(s: &Scenario, made: &W::Made) -> Told {
    let mut w = W::begin(s, made);
    let on = |w: &mut W, to: u64| {
        while w.now() < to {
            w.pass(TICK);
            w.watch();
        }
    };
    for (at, step) in &s.steps {
        on(&mut w, *at);
        w.does(step);
    }
    on(&mut w, s.storm);
    w.judge()
}

fn tried<W: World>(s: &Scenario, made: &W::Made) -> Result<Told, String> {
    catch_unwind(AssertUnwindSafe(|| run::<W>(s, made))).map_err(|e| e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default())
}

/// What a failure is about, without its numbers: a scenario with fewer steps has to fail for the same.
fn about(why: &str) -> String {
    why.lines().next().unwrap_or_default().chars().filter(|c| !c.is_ascii_digit()).take(60).collect()
}

/// The fewest steps found with which `s` fails as it did for `why`: leave out halves, then quarters, down to single ones, as long as that changes something.
fn shrink<W: World>(s: &Scenario, made: &W::Made, why: &str) -> Scenario {
    let (mut best, what) = (s.clone(), about(why));
    let mut len = best.steps.len().div_ceil(2);
    while len > 0 {
        let (mut from, mut less) = (0, false);
        while from < best.steps.len() {
            let mut t = best.clone();
            t.steps.drain(from..(from + len).min(t.steps.len()));
            if tried::<W>(&t, made).is_err_and(|e| about(&e) == what) {
                (best, less) = (t, true);
                println!("fails with {} steps", best.steps.len());
            } else {
                from += len;
            }
        }
        len = if len == 1 && less { 1 } else { len / 2 };
    }
    best
}

/// Run `all`, so many at once as `CHAOS_THREADS` says, and panic with those that failed. `CHAOS_SEED` and `CHAOS_SCENARIO` have another run in their place.
pub fn drive<W: World>(family: Family, all: Vec<Scenario>) -> Told {
    let number = |name: &str| std::env::var(name).ok().map(|s| s.parse::<u64>().unwrap_or_else(|e| panic!("{name}={s}: {e}")));
    let made = W::Made::default();
    let file = std::env::var("CHAOS_SCENARIO").ok().map(|f| serde_json::from_str(&std::fs::read_to_string(&f).unwrap()).unwrap_or_else(|e| panic!("{f}: {e}")));
    if let Some(s) = file.or_else(|| number("CHAOS_SEED").map(|seed| Scenario::draw(seed, family))) {
        println!("{s}");
        let Err(why) = tried::<W>(&s, &made).map(|told| println!("{told:?}")) else { return Told::new() };
        let (what, s) = if number("CHAOS_SHRINK").is_some() { ("with the fewest steps found: ", shrink::<W>(&s, &made, &why)) } else { ("", s) };
        panic!("{why}\n{what}{s}{}", serde_json::to_string(&s).unwrap());
    }
    let (next, begun) = (AtomicUsize::new(0), Instant::now());
    let (failed, sum) = (Mutex::new(vec![]), Mutex::new(Told::new()));
    std::thread::scope(|sc| {
        for _ in 0..(number("CHAOS_THREADS").unwrap_or(4) as usize).min(all.len()) {
            sc.spawn(|| {
                while let Some(s) = all.get(next.fetch_add(1, Relaxed)) {
                    let t = Instant::now();
                    match tried::<W>(s, &made) {
                        Ok(told) => {
                            println!("seed {}: {:?}, {} steps, {:.0?}: {told:?}", s.seed, s.kind, s.steps.len(), t.elapsed());
                            let mut sum = sum.lock().unwrap();
                            told.into_iter().for_each(|(k, n)| *sum.entry(k).or_default() += n);
                        }
                        Err(why) => {
                            println!("FAILED {why}\n{s}{}", serde_json::to_string(s).unwrap());
                            failed.lock().unwrap().push((s.seed, why));
                        }
                    }
                }
            });
        }
    });
    let (failed, sum, took) = (failed.into_inner().unwrap(), sum.into_inner().unwrap(), begun.elapsed().as_secs_f64());
    println!("{} scenarios in {took:.0} s, {:.0} an hour, {} failed; {sum:?}", all.len(), all.len() as f64 * 3_600.0 / took, failed.len());
    let list: Vec<String> = failed.iter().map(|(s, why)| format!("  {s}: {}", why.lines().next().unwrap_or_default())).collect();
    assert!(failed.is_empty(), "{} of {} scenarios failed ({family:?}):\n{}", failed.len(), all.len(), list.join("\n"));
    sum
}

/// The scenarios of a list: each line has the commit that it failed at, why, and the scenario.
fn listed(lines: &str, family: Family) -> Vec<Scenario> {
    let of = |l: &str| {
        let f: Vec<&str> = l.split('\t').collect();
        assert_eq!(f.len(), 3, "a commit, why, and a scenario: {l}");
        serde_json::from_str::<Scenario>(f[2]).unwrap_or_else(|e| panic!("{e}: {l}"))
    };
    let all = lines.lines().filter(|l| !l.is_empty() && !l.starts_with('#')).map(of);
    all.filter(|s| s.kind.family() == family).collect()
}

/// What failed once, as it was or with the steps that it did not need left out (`kept.tsv`).
pub fn kept(family: Family) -> Vec<Scenario> {
    listed(include_str!("kept.tsv"), family)
}

/// The kept scenarios with these seeds, on networks that settle by proofs.
pub fn proved(family: Family, seeds: &[u64]) -> Vec<Scenario> {
    let all: Vec<_> = kept(family).into_iter().filter(|s| seeds.contains(&s.seed)).map(|s| Scenario { proved: true, ..s }).collect();
    assert_eq!(all.len(), seeds.len(), "kept scenarios with these seeds");
    all
}

/// `n` scenarios that are other ones whenever the code is another: their seeds are drawn from the bytes of this very program.
pub fn fresh(family: Family, n: u64) -> Vec<Scenario> {
    let me = std::fs::read(std::env::current_exe().unwrap()).unwrap();
    // Above those of any sweep that somebody types.
    let from = (1 << 40) + (u64::from_le_bytes(blake3::hash(&me).as_bytes()[..8].try_into().unwrap()) >> 24);
    (from..from + n).map(|seed| Scenario::draw(seed, family)).collect()
}

/// `CHAOS_SEEDS=1000..3000`.
pub fn asked(family: Family) -> Vec<Scenario> {
    if ["CHAOS_SEED", "CHAOS_SCENARIO"].iter().any(|v| std::env::var_os(v).is_some()) {
        return vec![];
    }
    let s = std::env::var("CHAOS_SEEDS").expect("CHAOS_SEEDS=<first>..<past the last>");
    let (a, b) = s.split_once("..").expect("CHAOS_SEEDS=<first>..<past the last>");
    (a.parse().unwrap()..b.parse().unwrap()).map(|seed| Scenario::draw(seed, family)).collect()
}

/// `HARD_SEEDS=1000..3000`.
pub fn asked_hard() -> Vec<Scenario> {
    if ["CHAOS_SEED", "CHAOS_SCENARIO"].iter().any(|v| std::env::var_os(v).is_some()) {
        return vec![];
    }
    let s = std::env::var("HARD_SEEDS").expect("HARD_SEEDS=<first>..<past the last>");
    let (a, b) = s.split_once("..").expect("HARD_SEEDS=<first>..<past the last>");
    (a.parse().unwrap()..b.parse().unwrap()).map(Scenario::hard).collect()
}

/// A seed gives the same scenario every time, and a night of them has everything there is to draw, some storms with hardly anything in them and some where everybody goes down at once.
#[test]
fn every_kind_of_step_is_drawn() {
    // Keep the expected draws and the exhaustive match together. A new Step must say which networks draw it.
    macro_rules! coverage {
        ($($both:ident),+; $($committee:ident),+; $($kept:ident),+) => {
            fn kind(step: &Step) -> &'static str {
                match step {
                    $(Step::$both { .. } => stringify!($both),)+
                    $(Step::$committee { .. } => stringify!($committee),)+
                    $(Step::$kept { .. } => stringify!($kept),)+
                }
            }
            fn counts(family: Family) -> BTreeMap<&'static str, usize> {
                let mut counts = BTreeMap::from([$( (stringify!($both), 0) ),+]);
                if family == Family::Committee {
                    counts.extend([$( (stringify!($committee), 0) ),+]);
                }
                counts
            }
        };
    }
    coverage!(Pay, Stale, Again, Trade, Blind, Envelope, Order, Rush, Deposit, Down, Wall, Slow, Net, L1, Behind, Keeps, Reads; Gone, Dies, Rival; Ticket, Everything, Listed);

    for family in [Family::Committee, Family::Producers] {
        let all: Vec<Scenario> = (0..2_000).map(|n| Scenario::draw(n, family)).collect();
        assert!(all[7] == Scenario::draw(7, family) && all[7] == serde_json::from_str(&serde_json::to_string(&all[7]).unwrap()).unwrap());
        assert!(all.iter().all(|s| s.steps.is_sorted_by_key(|s| s.0) && s.steps.iter().all(|t| t.0 < s.storm)));
        let mut kinds = counts(family);
        for s in &all {
            let drawn: BTreeSet<_> = s.steps.iter().map(|(_, step)| kind(step)).collect();
            for name in drawn {
                *kinds.get_mut(name).unwrap_or_else(|| panic!("{family:?} drew {name} in seed {}", s.seed)) += 1;
            }
        }
        assert!(kinds.values().all(|n| *n >= 200), "{family:?}: {kinds:?}");
        let has = |of: &dyn Fn(&Scenario) -> bool| all.iter().filter(|s| of(s)).count();
        let downs = |s: &Scenario, of: &dyn Fn(usize, u64) -> bool| s.steps.iter().any(|t| matches!(&t.1, Step::Down { who, ms, .. } if of(who.len(), *ms)));
        let everybody = has(&|s| downs(s, &|n, _| n == s.kind.nodes().len()));
        // The vault's lease is 40 seconds here, and the last batches that anybody has with their proofs are 64.
        let (long, far) = (has(&|s| downs(s, &|_, ms| ms > 40_000)), has(&|s| downs(s, &|_, ms| ms > 150_000)));
        let quiet = has(&|s| s.steps.iter().all(|t| !matches!(t.1, Step::Down { .. } | Step::Wall { .. } | Step::Dies { .. } | Step::L1 { .. })));
        assert!(everybody >= 200 && long >= 200 && far >= 20 && quiet >= 5, "everybody down in {everybody}, longer than a lease in {long}, for good in {far}, and {quiet} quiet ones");
        println!("{family:?}: {kinds:?}; everybody down in {everybody}, longer than a lease in {long}, for good in {far}, {quiet} quiet");
    }
}
