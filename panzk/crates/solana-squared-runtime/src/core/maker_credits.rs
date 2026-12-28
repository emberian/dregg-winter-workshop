// SPDX-License-Identifier: AGPL-3.0-or-later
//! The maker can learn that a batch settled before it opens the orders.
//! Keep the aggregate due to each address until the payment journal has
//! synchronously recorded the frontier. None of this is consensus data.
use std::{collections::{BTreeMap, BTreeSet}, path::Path};
use serde::{Deserialize, Serialize};
use crate::{book::{DeskState, FeeMeter}, durable::Records, prover_market::{self, Event}};
use super::{Common, Flight, Sequencer, Strip, PROOF_FEE, digest_of, why};

type Address = [u8; 32];
type Fees = Vec<Event<u32>>;

// The DA script need not include an input seal. Keep the exact
// unassigned amount for audit even after delivering the known credits.
// It is never payable by replaying an old credit under a new sequence.
#[derive(Clone, Copy, Serialize, Deserialize)]
pub(super) struct Unassigned {
    fees: u64,
    carrier: u64,
    committee: u64,
    seat_bps: Option<u16>,
    // Without a historical policy the remaining fee pool can be
    // measured, but neither a split nor even sharing may be inferred.
    without_policy: u64,
}

#[derive(Clone, Serialize, Deserialize)]
struct Batch {
    unassigned: Option<Unassigned>,
    recorded: bool,
    recovered: bool,
    digest: [u8; 32],
    collected: u64,
    credits: BTreeMap<Address, u64>,
}

impl Batch {
    fn events(&self, seq: u64) -> Fees {
        let mut out = vec![];
        if self.collected > 0 { out.push(Event::Collected { seq, lamports: self.collected }); }
        out.extend(prover_market::credits(seq, &self.credits));
        if self.recovered { out.push(Event::Recovered { seq }); }
        out
    }
}

// A snapshot commits to the state but omits the individual charged legs.
// Re-execute the missing scripts from this independent cursor, leaving the
// live ledger free to follow the checkpoint and to produce new batches.
#[derive(Serialize, Deserialize)]
struct Missing {
    cursor: u64,
    makers: BTreeMap<u64, Origin>,
}

#[derive(Serialize, Deserialize)]
enum Entry {
    End,
    Locked(Origin),
    Fees(Batch),
    Scripts(Missing),
}

impl Entry {
    fn name(&self, seq: u64) -> String {
        let kind = match self { Self::End => "end", Self::Locked(_) => "lock", Self::Fees(_) => "batch", Self::Scripts(_) => "scripts" };
        format!("{kind}-{seq}")
    }
}

#[derive(Serialize, Deserialize)]
struct Record {
    version: u8,
    pre: Vec<u8>,
    network: [u8; 32],
    maker: Address,
    seq: u64,
    entry: Entry,
}

pub(super) struct Pending {
    files: Records,
    dir: std::path::PathBuf,
    uncertain: bool,
    turn: Option<u64>,
    locked: BTreeMap<u64, Origin>,
    network: [u8; 32],
    maker: Address,
    batches: BTreeMap<u64, Batch>,
    pub(super) locked_on_open: u64,
    held: BTreeMap<u64, Unassigned>,
    ends: BTreeSet<u64>,
    missing: BTreeMap<u64, Missing>,
    sent: Option<u64>,
}

impl Pending {
    pub(super) fn open(dir: &Path, network: [u8; 32], maker: Address) -> Result<Self, String> {
        let files = Records::open(dir).map_err(why)?;
        let mut p = Self {
            files, dir: dir.to_owned(), uncertain: true, turn: None, network, maker,
            locked_on_open: 0, held: BTreeMap::new(), batches: BTreeMap::new(), ends: BTreeSet::new(),
            missing: BTreeMap::new(), locked: BTreeMap::new(), sent: None,
        };
        p.refresh()?;
        Ok(p)
    }

    // A failed replacement can have renamed its file already. Keep the
    // exclusive Records lock, sync the directory and rebuild the indices
    // before the next attempt, even if this process never stopped.
    pub(super) fn refresh(&mut self) -> Result<(), String> {
        if !self.uncertain { return Ok(()); }
        std::fs::File::open(&self.dir).and_then(|d| d.sync_all()).map_err(why)?;
        self.batches.clear();
        self.ends.clear();
        self.held.clear();
        self.missing.clear();
        self.locked.clear();
        self.sent = None;
        for name in self.files.names().map_err(why)? {
            let r = self.read(&name)?;
            self.keep(r.seq, r.entry);
        }
        self.uncertain = false;
        Ok(())
    }

    fn read(&self, name: &str) -> Result<Record, String> {
        let bytes = self.files.get(name).map_err(why)?.ok_or("missing maker record")?;
        let r: Record = bincode::deserialize(&bytes).map_err(why)?;
        if r.version != 2 || r.network != self.network || r.maker != self.maker || name != r.entry.name(r.seq)
            || matches!(r.entry, Entry::Scripts(_)) == r.pre.is_empty() {
            return Err("maker record for a different network, producer or batch".into());
        }
        Ok(r)
    }

    fn keep(&mut self, seq: u64, entry: Entry) {
        match entry {
            Entry::Locked(origin) => { self.locked.insert(seq, origin); }
            Entry::End => { self.ends.insert(seq); }
            Entry::Fees(b) => {
                if let Some(u) = b.unassigned { self.held.insert(seq, u); }
                if b.recorded { self.batches.remove(&seq); } else { self.batches.insert(seq, b); }
            }
            Entry::Scripts(m) => { self.missing.insert(seq, m); }
        }
    }

    fn put(&mut self, seq: u64, entry: Entry, pre: Option<&DeskState>) -> Result<(), String> {
        self.replace(seq, entry, pre.map(DeskState::to_bytes).unwrap_or_default())
    }

    fn replace(&mut self, seq: u64, entry: Entry, pre: Vec<u8>) -> Result<(), String> {
        self.refresh()?;
        let r = Record { version: 2, pre, network: self.network, maker: self.maker, seq, entry };
        let bytes = bincode::serialize(&r).map_err(why)?;
        self.uncertain = true;
        self.files.put(&r.entry.name(seq), &bytes).map_err(why)?;
        self.uncertain = false;
        self.keep(seq, r.entry);
        Ok(())
    }

    fn remove(&mut self, name: &str) -> Result<(), String> {
        self.uncertain = true;
        self.files.remove(name).map_err(why)?;
        self.uncertain = false;
        Ok(())
    }

    // An older binary may have appended the complete step before
    // delivering all its effects. Only its script can still be metered.
    // A preconfirmation is the maker's own signature, even when the
    // corresponding locked block has since aged out. A jump has no such
    // signature, so there we need the retained block.
    pub(super) fn restored(&mut self, c: &Common, h: &super::super::Header, preconf: Option<&super::RecordedPreconf>, meter: &FeeMeter) -> Result<(), String> {
        let seq = h.seq;
        if !meter.refunds.values().any(|&amount| amount != 0) { return Ok(()); }
        let digest = digest_of(h);
        if let Some(b) = self.batches.get(&seq) {
            if b.digest != digest { return Err("maker credit disagrees with the logged batch".into()); }
            return Ok(());
        }
        if self.held.contains_key(&seq) { return Ok(()); }
        let mine = c.chain.as_ref().and_then(|k| k.block(seq).filter(|_| seq < k.locked())).map_or_else(
            || preconf.is_some_and(|r| r.preconf.instance == self.network && r.preconf.seq == seq && r.preconf.digest == digest
                && super::signed_by(&self.maker, &r.preconf.to_bytes(), &r.signature)),
            |b| b.producer == self.maker,
        );
        if mine {
            // The old log contains no historical sharing policy or input
            // seal. Recover only the charged excess. A combined credit
            // already recorded under (seq, payer) remains authoritative.
            self.stage(seq, digest, &prover_market::credits(seq, &meter.refunds))?;
        }
        Ok(())
    }

    // The first allocation wins, including any overlap of the maker, a
    // seat and a refund address. A restarted flight can gather a new seal.
    pub(super) fn stage(&mut self, seq: u64, digest: [u8; 32], events: &[Event<u32>]) -> Result<Fees, String> {
        self.store(seq, digest, events, None)
    }

    pub(super) fn store(&mut self, seq: u64, digest: [u8; 32], events: &[Event<u32>], unassigned: Option<Unassigned>) -> Result<Fees, String> {
        self.refresh()?;
        if let Some(b) = self.batches.get(&seq) {
            if b.digest != digest { return Err("different maker batch at this sequence".into()); }
            return Ok(b.events(seq));
        }
        if self.held.contains_key(&seq) { return Err("maker batch has already been recorded".into()); }
        let recovered = self.waits_for(seq);
        let mut b = Batch { digest, recovered, unassigned, recorded: false, collected: 0, credits: BTreeMap::new() };
        for &event in events {
            match event {
                Event::Collected { seq: n, lamports } if n == seq && b.collected == 0 => b.collected = lamports,
                Event::Credit { seq: n, who, lamports } if n == seq && lamports > 0 && b.credits.insert(who, lamports).is_none() => {}
                _ => return Err("expected a single aggregate per batch and address".into()),
            }
        }
        if let Some(u) = unassigned {
            let paid = b.credits.values().map(|&n| u128::from(n)).sum::<u128>() + u128::from(b.collected);
            if paid + u128::from(u.carrier) + u128::from(u.committee) + u128::from(u.without_policy) != u128::from(u.fees) {
                return Err("maker allocation does not balance".into());
            }
        }
        let out = b.events(seq);
        self.put(seq, Entry::Fees(b), None)?;
        Ok(out)
    }

    // A failed rename or directory sync can leave the new LedgerBase
    // installed but the old head live. Only reopening can then decide
    // whether the independent replay cursor belongs to the installed log.
    pub(super) fn before_advance(&mut self, wal: &crate::wal::Wal, head: u64) -> Result<(), String> {
        wal.ensure_current().map_err(|e| e.to_string())?;
        self.discard_uncommitted(head)
    }

    // Recording a missing script comes before compacting the ledger.
    // If that operation failed, the live (or restored) head still has
    // the predecessor. Let it open normally or take another snapshot.
    pub(super) fn discard_uncommitted(&mut self, head: u64) -> Result<(), String> {
        self.refresh()?;
        while let Some((&start, _)) = self.missing.range(head..).next() {
            self.remove(&format!("scripts-{start}"))?;
            self.missing.remove(&start);
        }
        Ok(())
    }

    // Track actual L1 ends until the ledger can cross them. A checkpoint
    // inside a joint settlement is never itself a payment boundary.
    pub(super) fn observe(&mut self, next: u64, head: u64) -> Result<(), String> {
        self.refresh()?;
        if (next > head || !self.missing.is_empty()) && !self.ends.contains(&next) {
            self.put(next, Entry::End, None)?;
        }
        Ok(())
    }

    pub(super) fn ready(&mut self, next: u64, head: u64) -> Result<Fees, String> {
        self.observe(next, head)?;
        let end = if next <= head {
            next
        } else {
            let Some(&end) = self.ends.range(..=head).next_back() else { return Ok(vec![]) };
            end
        };
        if self.sent == Some(end) && self.batches.range(..end).next().is_none() { return Ok(vec![]); }
        // The recorder commits these in order. A gap cannot be created
        // below the journal frontier. A lost vector is repeated intact.
        let mut out = vec![];
        for m in self.missing.values() {
            out.extend(m.makers.range(..end).map(|(&seq, _)| Event::Awaiting { seq }));
        }
        for (&seq, b) in self.batches.range(..end) {
            // The batch file can be durable before the cursor replacement.
            if !self.waits_for(seq) { out.extend(b.events(seq)); }
        }
        out.push(Event::Settled { next: end });
        if out.len() == 1 { self.sent = Some(end); }
        Ok(out)
    }

    pub(super) fn recorded(&mut self, end: u64) -> Result<(), String> {
        self.refresh()?;
        for n in self.batches.range(..end).map(|(&n, _)| n).collect::<Vec<_>>() {
            if self.waits_for(n) { continue; }
            if self.held.contains_key(&n) {
                let mut b = self.batches[&n].clone();
                b.recorded = true;
                self.put(n, Entry::Fees(b), None)?;
            } else {
                self.remove(&format!("batch-{n}"))?;
                self.batches.remove(&n);
            }
        }
        for n in self.locked.range(..end).map(|(&n, _)| n).collect::<Vec<_>>() {
            if !self.waits_for(n) && !self.held.contains_key(&n) {
                self.remove(&format!("lock-{n}"))?;
                self.locked.remove(&n);
            }
        }
        let keep = !self.missing.is_empty();
        while let Some(&n) = self.ends.first().filter(|&&n| n < end || n == end && !keep) {
            self.remove(&format!("end-{n}"))?;
            self.ends.remove(&n);
        }
        self.sent = Some(end);
        Ok(())
    }

    pub(super) fn status(&self) -> serde_json::Value {
        serde_json::json!({
            "waiting_for_script": self.request(),
            "waiting_batches": self.missing.values().map(|m| m.makers.len()).sum::<usize>(),
            "first_locked_batch": self.locked.first_key_value().map(|(&n, o)| (n, hex::encode(&o.batch))),
            "reload_required": self.uncertain,
            "unassigned_batches": self.held.len(),
            "first_unassigned": self.held.first_key_value().map(|(&seq, _)| seq),
            "unassigned_committee_lamports": self.held.values().map(|u| u128::from(u.committee)).sum::<u128>().to_string(),
            "unknown_policy_batches": self.held.values().filter(|u| u.seat_bps.is_none()).count(),
            "fees_without_policy_lamports": self.held.values().map(|u| u128::from(u.without_policy)).sum::<u128>().to_string(),
        })
    }

    pub(super) fn request(&self) -> Option<u64> {
        self.missing.first_key_value().map(|(_, m)| m.cursor)
    }

    fn waits_for(&self, seq: u64) -> bool {
        self.missing.range(..=seq).next_back().is_some_and(|(_, m)| m.makers.contains_key(&seq))
    }

    pub(super) fn wants(&self, seq: u64) -> Option<u64> {
        self.missing.range(..=seq).next_back().filter(|(_, m)| m.cursor == seq).map(|(&start, _)| start)
    }

    // One unavailable prefix must not starve a later checkpoint.
    pub(super) fn next_request(&mut self, head: u64) -> Option<u64> {
        let (&start, m) = self.missing.range(..head).find(|(n, _)| self.turn.is_none_or(|t| **n > t))
            .or_else(|| self.missing.range(..head).next())?;
        self.turn = Some(start);
        (m.cursor < head).then_some(m.cursor)
    }
}

// Bind attribution before a checkpoint, a new voter table or a restart
// can remove the original locked block. The record also binds the local
// network and maker. A DA server's key never identifies a beneficiary.
#[derive(Clone, Serialize, Deserialize)]
struct Origin {
    batch: Vec<u8>,
    epoch: u64,
    orders: Option<(u8, Vec<Vec<u8>>)>,
    policy: Policy,
    roster: Vec<Address>,
}

impl Origin {
    fn orders(b: &super::BlindBatch) -> (u8, Vec<Vec<u8>>) {
        (b.lane.round, b.slotted().map(|o| o.digest(&b.lane).to_vec()).collect())
    }

    fn check(&self, c: &Common, maker: Address, s: &Strip) -> Result<(), String> {
        let h = &s.header;
        if h.epoch != self.epoch || c.chain.as_ref().and_then(|k| k.block(h.seq)).is_some_and(|b| b.producer != maker || b.batch.as_slice() != self.batch) {
            return Err("another locked batch for the maker".into());
        }
        if let Some((round, orders)) = &self.orders {
            let lane = super::Lane { instance: h.instance, epoch: h.epoch, seq: h.seq, round: *round };
            let script = s.script.as_deref().and_then(super::Script::from_bytes).ok_or("missing maker script")?;
            if !script.opened.iter().filter(|u| u.order.slotted()).map(|u| u.order.digest(&lane).to_vec()).eq(orders.iter().cloned()) {
                return Err("maker script has different locked orders".into());
            }
        }
        Ok(())
    }
}

// Fee sharing uses the original roster and exactly the signers of the
// retained seal or lock, never the server's identity or today's stake.
#[derive(Clone, Serialize, Deserialize)]
enum Policy {
    Refunds,
    NoSigners(u16),
    Unknown,
    Split { seat_bps: u16, payees: Vec<Address>, weights: Option<Vec<u64>> },
}

impl Policy {
    fn flight(bps: Option<u16>, multi: bool, f: &Flight) -> Result<Self, String> {
        let Some(seat_bps) = bps else { return Ok(Self::Refunds) };
        let weights = match (multi, &f.sealed) {
            (false, _) => None,
            (true, Some(sealed)) => Some(sealed.seal.as_ref().ok_or("missing input seal for fee sharing")?.1.clone()),
            (true, None) => Some(f.lock_stakes.clone().ok_or("missing predecessor stake for the batch lock")?),
        };
        Ok(Self::Split { seat_bps, payees: f.payees.clone(), weights })
    }

    fn allocate(&self, maker: Address, seq: u64, closing: u64, meter: &FeeMeter, children: u64) -> Result<(Fees, Option<Unassigned>), String> {
        if matches!(self, Self::Refunds) { return Ok((prover_market::credits(seq, &meter.refunds), None)); }
        // A draw and a collection can occur in the same batch.
        let fees = closing.checked_sub(meter.opening_fees).ok_or("fee balance fell after opening")?;
        let child_fees = children.checked_mul(PROOF_FEE).ok_or("child fee overflow")?;
        match self {
            Self::Refunds => unreachable!(),
            Self::Split { seat_bps, payees, weights } => {
                let events = prover_market::allocate(seq, fees, meter, child_fees, *seat_bps, maker, payees, weights.as_deref())?.1;
                Ok((events, None))
            }
            Self::Unknown => {
                let known = meter.refunds.values().copied().try_fold(meter.void_cost, u64::checked_add).ok_or("refund overflow")?;
                let without_policy = fees.checked_sub(known).ok_or("unfunded void refunds")?;
                let held = Unassigned { fees, carrier: meter.void_cost, committee: 0, seat_bps: None, without_policy };
                Ok((prover_market::credits(seq, &meter.refunds), Some(held)))
            }
            Self::NoSigners(seat_bps) => {
                let (shares, credits) = prover_market::before_signers(fees, meter, child_fees, *seat_bps, maker)?;
                let mut events = vec![];
                if shares.prover != 0 { events.push(Event::Collected { seq, lamports: shares.prover }); }
                events.extend(prover_market::credits(seq, &credits));
                let held = (shares.committee != 0).then_some(Unassigned {
                    fees, seat_bps: Some(*seat_bps), carrier: shares.settler + meter.void_cost, committee: shares.committee, without_policy: 0,
                });
                Ok((events, held))
            }
        }
    }
}

impl Sequencer {
    pub(in crate::core) fn record_frontier(&mut self, end: u64) -> Result<(), String> {
        self.pending.recorded(end)
    }

    pub(super) fn opening_fees(&self, c: &Common, a: &crate::book::Assembled) -> Result<(Fees, Option<Unassigned>), String> {
        let f = self.flight.as_ref().ok_or("no flight")?;
        let seq = a.header.seq;
        // Batches without a paid excess follow the ordinary policy.
        let policy = match self.pending.locked.get(&seq) {
            Some(origin) if a.meter.refunds.values().any(|&n| n > 0) => origin.policy.clone(),
            _ => Policy::flight(self.shares_fees, c.chain.is_some(), f)?,
        };
        let inside = a.proofs.iter().filter(|p| matches!(p, super::Proof::Child(_))).count() as u64;
        policy.allocate(self.me(), seq, a.after.ledger.fees, &a.meter, inside)
    }

    /// Freeze the actual locked maker and ledger policy before sending
    /// any requests for releases. Capture a later input seal only when
    /// both its original roster and epoch still match the recorded lock.
    pub(super) fn remember_lock(&mut self, c: &Common, f: &Flight) -> Result<(), String> {
        self.pending.refresh()?;
        let lane = f.p.blind.lane;
        let Some(block) = f.block.as_ref().filter(|b| b.producer == self.me()) else { return Ok(()) };
        if f.p.blind.slotted().take(2).count() != 2 { return Ok(()); }
        if f.p.lock.is_none() || block.batch != f.root || block.seq != lane.seq {
            return Err("maker flight is not its lock".into());
        }
        if let Some(origin) = self.pending.locked.get(&lane.seq) {
            return if origin.batch != f.root.as_slice() || origin.epoch != lane.epoch {
                Err("another maker lock at this height".into())
            } else { Ok(()) };
        }
        let known = lane.seq >= self.pending.locked_on_open;
        let same = known && lane.epoch == c.com.roster.epoch;
        let policy = match self.shares_fees {
            _ if !known => Policy::Unknown,
            None => Policy::Refunds,
            Some(bps) if same => Policy::flight(Some(bps), true, f).unwrap_or(Policy::NoSigners(bps)),
            Some(bps) => Policy::NoSigners(bps),
        };
        let origin = Origin {
            batch: block.batch.to_vec(), epoch: lane.epoch, orders: Some(Origin::orders(&f.p.blind)), policy,
            roster: if same { f.payees.clone() } else { vec![] },
        };
        self.pending.put(lane.seq, Entry::Locked(origin), None)
    }

    pub(super) fn remember_seal(&mut self, c: &Common) -> Result<(), String> {
        self.pending.refresh()?;
        let Some(f) = &self.flight else { return Ok(()) };
        let seq = f.p.blind.lane.seq;
        let Some(origin) = self.pending.locked.get(&seq) else { return Ok(()) };
        let Policy::NoSigners(bps) = origin.policy else { return Ok(()) };
        if origin.batch != f.root.as_slice() || origin.epoch != c.com.roster.epoch || origin.roster != f.payees { return Ok(()); }
        if let Ok(policy) = Policy::flight(Some(bps), true, f) {
            self.pending.put(seq, Entry::Locked(Origin { policy, ..origin.clone() }), None)?;
        }
        Ok(())
    }

    fn responsible(&self, c: &Common, seq: u64) -> Option<Origin> {
        if let Some(origin) = self.pending.locked.get(&seq) { return Some(origin.clone()); }
        let k = c.chain.as_ref()?;
        let b = k.block(seq)?;
        if seq >= k.locked() || b.producer != self.me() { return None; }
        let body = c.body_at(seq);
        if body.as_ref().is_some_and(|b| b.blind.slotted().take(2).count() < 2) { return None; }
        // No saved policy or seal in a legacy capture. A retained lock
        // can establish the producer, never the previous sharing setting.
        Some(Origin {
            batch: b.batch.to_vec(), epoch: c.env.shares.epoch_of(seq),
            orders: body.map(|b| Origin::orders(&b.blind)), policy: Policy::Unknown, roster: vec![],
        })
    }

    // Capture known maker obligations before a checkpoint discards the
    // flight and its predecessor. Skip long pruned prefixes in one step.
    pub(super) fn remember_skipped(&mut self, c: &Common, end: u64) -> Result<(), String> {
        let Some(k) = &c.chain else { return Ok(()) };
        let start = self.head.seq;
        self.remember_seal(c)?;
        let mut makers: BTreeMap<_, _> = self.pending.locked.range(start..end)
            .filter(|(seq, _)| !self.pending.batches.contains_key(seq)).map(|(&n, o)| (n, o.clone())).collect();
        for seq in start.max(k.first())..end.min(k.locked()) {
            if !self.pending.batches.contains_key(&seq) && !makers.contains_key(&seq)
                && let Some(origin) = self.responsible(c, seq) {
                makers.insert(seq, origin);
            }
        }
        if !makers.is_empty() {
            self.pending.put(start, Entry::Scripts(Missing { cursor: start, makers }), Some(&self.head))?;
        }
        Ok(())
    }

    pub(super) fn script_fees(&mut self, c: &Common, s: &Strip, after: &DeskState, meter: &FeeMeter, children: u64) -> Result<Fees, String> {
        let seq = s.header.seq;
        self.remember_seal(c)?;
        let Some(origin) = self.responsible(c, seq) else { return Ok(vec![]) };
        origin.check(c, self.me(), s)?;
        if !meter.refunds.values().any(|&n| n > 0) { return Ok(vec![]); }
        let (fees, held) = origin.policy.allocate(self.me(), seq, after.ledger.fees, meter, children)?;
        self.pending.store(seq, digest_of(&s.header), &fees, held)
    }

    pub(super) fn recover_fees(&mut self, c: &mut Common, s: &Strip) -> Result<Fees, String> {
        self.pending.refresh()?;
        let start = self.pending.wants(s.header.seq).ok_or("no outstanding maker batch")?;
        let name = format!("scripts-{start}");
        let r = self.pending.read(&name)?;
        let Entry::Scripts(mut m) = r.entry else { return Err("missing maker scripts".into()) };
        let pre = DeskState::from_bytes(&c.env, &r.pre)?;
        let seq = s.header.seq;
        if seq != pre.seq || seq != m.cursor { return Err("unexpected maker script".into()); }
        c.check_strip(s)?;
        let result = c.metered_again(&pre, s);
        c.env.knows_windows(&self.head.seats, self.head.seq);
        let (after, meter, children) = result?;
        let mut fees = vec![];
        if let Some(origin) = m.makers.remove(&seq) {
            origin.check(c, self.me(), s)?;
            // An empty verified replay closes its marker too. No ordinary
            // fee claim is invented for a batch without excess void charges.
            let (events, held) = if meter.refunds.values().any(|&n| n > 0) {
                origin.policy.allocate(self.me(), seq, after.ledger.fees, &meter, children)?
            } else {
                (vec![], None)
            };
            fees = self.pending.store(seq, digest_of(&s.header), &events, held)?;
        }
        // Publish all credits durably before advancing the independent
        // cursor. A crash between the two operations repeats one batch.
        if m.makers.is_empty() {
            self.pending.remove(&name)?;
            self.pending.missing.remove(&start);
        } else {
            m.cursor = after.seq;
            self.pending.put(start, Entry::Scripts(m), Some(&after))?;
        }
        Ok(fees)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prover_market::Event::{Credit, Collected, Settled};

    #[test]
    fn credits_follow_only_observed_ends_even_as_the_tip_moves() {
        let dir = tempfile::tempdir().unwrap();
        let reopen = || Pending::open(dir.path(), [1; 32], [2; 32]).unwrap();
        let mut p = reopen();
        let fees = [
            Collected { seq: 2, lamports: 8 },
            Credit { seq: 2, who: [11; 32], lamports: 90 },
            Credit { seq: 2, who: [12; 32], lamports: 33 },
        ];
        let other = Credit { seq: 4, who: [11; 32], lamports: 1 };
        p.stage(2, [3; 32], &fees).unwrap();
        p.stage(2, [3; 32], &fees).unwrap();
        assert!(p.stage(2, [7; 32], &fees).is_err());
        // A two-batch root landed while this node was in its middle.
        // The original boundary must survive a stopped process too.
        assert!(p.ready(4, 3).unwrap().is_empty());
        drop(p);
        assert!(Pending::open(dir.path(), [1; 32], [17; 32]).is_err());
        assert!(Pending::open(dir.path(), [8; 32], [2; 32]).is_err());
        let mut p = reopen();
        assert!(p.ready(6, 3).unwrap().is_empty());
        p.stage(4, [4; 32], &[other]).unwrap();
        let mut expected = fees.to_vec();
        expected.push(Settled { next: 4 });
        // The head is now inside the following root. A replay must not
        // settle at 5, or make the earlier root wait for 6 or 9.
        assert_eq!(p.ready(9, 5).unwrap(), expected);
        assert_eq!(p.ready(9, 5).unwrap(), expected, "the entire effect vector was lost");
        drop(p);
        let mut p = reopen();
        assert_eq!(p.ready(9, 5).unwrap(), expected);
        p.recorded(4).unwrap();
        drop(p);
        let mut p = reopen();
        assert_eq!(p.ready(10, 7).unwrap(), [other, Settled { next: 6 }]);
        p.recorded(6).unwrap();
        assert_eq!(p.ready(10, 10).unwrap(), [Settled { next: 10 }]);
        p.recorded(10).unwrap();
        drop(p);
        assert!(crate::durable::Records::open(dir.path()).unwrap().names().unwrap().is_empty());
    }

    #[test]
    fn interrupted_maker_writes_preserve_the_entire_set_or_none() {
        for step in crate::durable::Step::ALL {
            let dir = tempfile::tempdir().unwrap();
            let reopen = || Pending::open(dir.path(), [1; 32], [2; 32]).unwrap();
            let mut p = reopen();
            let credits = [
                Credit { seq: 0, who: [10; 32], lamports: 49 },
                Credit { seq: 0, who: [11; 32], lamports: 50 },
            ];
            p.files.stop_after(step);
            assert!(p.stage(0, [3; 32], &credits).is_err());
            drop(p);
            let mut p = reopen();
            let mut expected = credits.to_vec();
            expected.push(Settled { next: 1 });
            assert!(p.ready(1, 0).unwrap().is_empty());
            let saved = p.batches.get(&0).map(|b| b.events(0)).unwrap_or_default();
            assert!(saved.is_empty() || saved == credits, "{step:?}");
            // In either case the sequence did not advance on failure.
            // Re-execution is allowed, and can only produce one set.
            drop(p);
            let mut p = reopen();
            p.stage(0, [3; 32], &credits).unwrap();
            assert_eq!(p.ready(1, 1).unwrap(), expected);
        }
    }

    // The storage test treats the predecessor as opaque. The consensus
    // test exercises the same replacement with serialized DeskStates.
    #[test]
    fn interrupted_cursor_is_reread_without_restarting_or_blocking_other_checkpoints() {
        use crate::durable::Step;
        for step in Step::ALL {
            let dir = tempfile::tempdir().unwrap();
            let open = || Pending::open(dir.path(), [1; 32], [2; 32]).unwrap();
            let mut p = open();
            let origin = || Origin { epoch: 7, batch: vec![9; 50], orders: None, policy: Policy::Refunds, roster: vec![] };
            let missing = |cursor, seq| Entry::Scripts(Missing { cursor, makers: [(seq, origin())].into() });
            p.replace(1, missing(1, 3), vec![1]).unwrap();
            p.replace(5, missing(5, 5), vec![5]).unwrap();
            p.files.stop_after(step);
            assert!(p.replace(1, missing(2, 3), vec![2]).is_err());
            assert!(p.uncertain);
            p.refresh().unwrap();
            let actual = if matches!(step, Step::Written | Step::Linked) { 1 } else { 2 };
            assert_eq!(p.next_request(7), Some(actual));
            assert_eq!(p.read("scripts-1").unwrap().pre, [actual as u8]);
            assert_eq!(p.next_request(7), Some(5));
            let gaps = [Event::Awaiting { seq: 3 }, Event::Awaiting { seq: 5 }, Settled { next: 7 }];
            assert_eq!(p.ready(7, 7).unwrap(), gaps);
            assert_eq!(p.ready(7, 7).unwrap(), gaps, "unacknowledged vector");
            p.recorded(7).unwrap();
            // Empty replay after the observation. A failed cursor write
            // cannot let its batch be forgotten on acknowledgement.
            assert_eq!(p.store(5, [9; 32], &[], None).unwrap(), [Event::Recovered { seq: 5 }]);
            p.recorded(7).unwrap();
            assert!(p.batches.contains_key(&5));
            p.remove("scripts-5").unwrap();
            p.missing.remove(&5);
            drop(p);
            let mut p = open();
            assert_eq!(p.ready(9, 8).unwrap(), [
                Event::Awaiting { seq: 3 }, Event::Recovered { seq: 5 }, Settled { next: 7 },
            ]);
            p.recorded(7).unwrap();
            assert!(p.batches.is_empty());
            assert_eq!(p.next_request(8), Some(actual));
        }
    }

    #[test]
    fn interrupted_split_is_not_replaced_by_the_retry_in_this_process() {
        use crate::durable::Step;
        for step in Step::ALL {
            let dir = tempfile::tempdir().unwrap();
            let mut p = Pending::open(dir.path(), [1; 32], [2; 32]).unwrap();
            let credit = |n| Credit { seq: 1, who: [3; 32], lamports: n };
            p.files.stop_after(step);
            assert!(p.stage(1, [9; 32], &[credit(77)]).is_err());
            let expected = if matches!(step, Step::Written | Step::Linked) { 11 } else { 77 };
            assert_eq!(p.stage(1, [9; 32], &[credit(11)]).unwrap(), [credit(expected)]);
            assert_eq!(p.ready(2, 2).unwrap(), [credit(expected), Settled { next: 2 }]);
        }
    }

    #[test]
    fn an_unknown_split_remains_distinct_from_an_unassigned_committee() {
        let dir = tempfile::tempdir().unwrap();
        let open = || Pending::open(dir.path(), [0; 32], [1; 32]).unwrap();
        let meter = FeeMeter { opening_fees: 15, void_cost: 10, refunds: [([2; 32], 5), ([3; 32], 5)].into(), ..Default::default() };
        let mut p = open();
        let (fees, held) = Policy::Unknown.allocate([1; 32], 1, 95, &meter, 0).unwrap();
        assert_eq!(fees, prover_market::credits(1, &meter.refunds));
        p.store(1, [7; 32], &fees, held).unwrap();
        p.recorded(2).unwrap();
        drop(p);
        let mut p = open();
        assert_eq!(p.status()["fees_without_policy_lamports"], "60");
        assert_eq!(p.status()["unknown_policy_batches"], 1);
        assert_eq!(p.status()["unassigned_committee_lamports"], "0");
        assert_eq!(p.ready(2, 2).unwrap(), [Settled { next: 2 }]);
    }

    #[test]
    fn missing_signers_keep_exact_unassigned_fees_and_cannot_replace_a_full_split() {
        let (maker, other) = ([1; 32], [2; 32]);
        let dir = tempfile::tempdir().unwrap();
        let open = || Pending::open(dir.path(), [0; 32], maker).unwrap();
        let meter = FeeMeter {
            opening_fees: 15, data: 10, proving: 10, void_cost: 10,
            refunds: [(maker, 5), (other, 5)].into(), ..Default::default()
        };
        let mut p = open();
        let partial = Policy::NoSigners(5000);
        assert!(partial.allocate(maker, 0, 34, &meter, 0).is_err());
        let (fees, held) = partial.allocate(maker, 0, 95, &meter, 0).unwrap();
        let u = held.unwrap();
        assert_eq!((u.fees, u.carrier, u.committee), (80, 20, 20));
        assert_eq!(fees, [
            Collected { seq: 0, lamports: 10 },
            Credit { seq: 0, who: maker, lamports: 25 },
            Credit { seq: 0, who: other, lamports: 5 },
        ]);
        let wrong = Unassigned { committee: 21, ..u };
        assert!(p.store(0, [9; 32], &fees, Some(wrong)).is_err());
        p.store(0, [9; 32], &fees, held).unwrap();
        drop(p);
        let mut p = open();
        let mut expected = fees.clone();
        expected.push(Settled { next: 1 });
        assert_eq!(p.ready(1, 1).unwrap(), expected);
        p.recorded(1).unwrap();
        drop(p);
        let mut p = open();
        assert_eq!(p.ready(1, 1).unwrap(), [Settled { next: 1 }]);
        assert_eq!(p.status()["unassigned_committee_lamports"], "20");
        assert_eq!(p.held[&0].committee, 20);
        let full = Policy::Split { seat_bps: 5000, payees: vec![maker, other], weights: Some(vec![3, 1]) };
        let (all, none) = full.allocate(maker, 1, 95, &meter, 0).unwrap();
        assert!(none.is_none());
        assert_eq!(all, [
            Collected { seq: 1, lamports: 10 },
            Credit { seq: 1, who: maker, lamports: 40 },
            Credit { seq: 1, who: other, lamports: 10 },
        ]);
        p.stage(1, [8; 32], &all).unwrap();
        drop(p);
        let mut p = open();
        let (late, held) = partial.allocate(maker, 1, 95, &meter, 0).unwrap();
        assert_eq!(p.store(1, [8; 32], &late, held).unwrap(), all);
        assert_eq!(p.held.len(), 1);
    }
}
