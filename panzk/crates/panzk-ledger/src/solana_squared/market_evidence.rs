// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a receiver takes as knowledge of a chain's state, for a market's rule ([`super::market_rule`]).
//!
//! A receiver follows chains by itself ([`Seen`]): the roots of ledgers that it settled, the slots of Solana whose receipts it received, the blocks under a head of Ethereum that is final.
//! Evidence ([`Shown`]) opens a block of a state under one of those, and nobody signs it. So whoever has the state resolves a market, and all come to one number:
//!
//! * **a ledger** (Lean `PanZk.Zkvm.MarketEvidence`): a record of the state under its root ([`dsig_solana_wire::wind_out::account`]), and a way down from one of its blocks, to a word of
//!   what the account's commitment is of. The state at a slot is that after its last batch, so a slot is read when a later one is settled;
//! * **Solana** (Lean `Solana.MarketAccount`): the account as the last slot that wrote it left it, opened in that slot's bank step, and for every slot since that it wrote no such account;
//! * **Ethereum** (Lean `Solana.MarketAccount`, `Dreggference.Evm.MarketEvidence`): the state root of a block under a final one, by its headers down from that block's hash (`EvmAncestry`), a path in the
//!   state trie, and one in the account's storage. A state root alone names no block: the store of Ethereum's light client has the final beacon root and its execution state root and neither
//!   the block's number nor its hash, so a head comes from an opening of the block hash under that beacon root, and never from a header that merely has the state root in it.

use std::collections::BTreeMap;

use dreggference_wire::solana_fill::evidence::state::{Header, header, storage_word};
use dsig_solana_wire::claim_run::Reader;
use dsig_solana_wire::ledger_run::{compress, wide};
use dsig_solana_wire::wind_out;

use super::market_rule::{Block, Feed, Rule};
use super::step::{Ledger, Root};
use crate::solana_slot::account_proof::{AccountInfoProof, LightClientSlotAnchor, SilenceProof};

// --- What a receiver holds ---

/// What a receiver knows of chains by having followed them.
#[derive(Clone, Debug, Default)]
pub struct Seen {
    pub ledgers: BTreeMap<Root, Settled>,
    /// By the genesis hash.
    pub solana: BTreeMap<[u8; 32], Slots>,
    /// By the chain id.
    pub evm: BTreeMap<u64, Blocks>,
}

impl Seen {
    /// Highest time at which a receiver can authenticate this feed. A ledger batch at
    /// slot n closes slots through n - 1, since another batch may still land at n.
    pub fn finalized_tip(&self, feed: &Feed, here: &Root) -> Option<u64> {
        match feed {
            Feed::Evm { chain, .. } => Some(*self.evm.get(chain)?.0.last_key_value()?.0),
            Feed::Solana { chain, .. } => Some(self.solana.get(chain)?.span()?.1),
            Feed::Ledger { inst, .. } => {
                let settled = self.ledgers.get(if *inst == Feed::HERE { here } else { inst })?;
                let tip = settled.0.last_key_value()?.0.checked_sub(1)?;
                settled.at(tip).map(|_| tip)
            }
        }
    }
}

/// The roots of a ledger as it was settled, without a gap from the first on.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Settled(BTreeMap<u64, Root>);

impl Settled {
    /// The state after the next batch, whose slot is `slot`.
    pub fn push(&mut self, slot: u64, root: Root) -> Result<(), String> {
        if self.0.last_key_value().is_some_and(|l| *l.0 > slot) {
            return Err("a batch before the last one".into());
        }
        self.0.insert(slot, root);
        Ok(())
    }

    /// The root that stood after slot `t`, once a later slot is settled.
    pub fn at(&self, t: u64) -> Option<&Root> {
        self.0.last_key_value().filter(|l| *l.0 > t)?;
        self.0.range(..=t).next_back().map(|e| e.1)
    }

    /// Forget what is before `slot`, but the state that stood there.
    pub fn forget(&mut self, slot: u64) {
        if let Some(first) = self.0.range(..=slot).next_back().map(|e| *e.0) {
            self.0 = self.0.split_off(&first);
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (u64, &Root)> {
        self.0.iter().map(|e| (*e.0, e.1))
    }
}

/// Consecutive slots of Solana that a receiver received the receipts of ([`crate::solana_slot::stream::WarmChainReceiver`]), each the child of the one before.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Slots(Vec<LightClientSlotAnchor>);

impl Slots {
    /// The next one, as `receive_next_slot` gave it to this receiver. A slot that is left out could have written an account that the others are silent of.
    pub fn push(&mut self, a: LightClientSlotAnchor) -> Result<(), String> {
        if self.0.last().is_some_and(|l| l.slot.checked_add(1) != Some(a.slot)) {
            return Err("not the slot after the last one".into());
        }
        self.0.push(a);
        Ok(())
    }

    /// Which is the last slot up to `t`, once the chain is past it or at it.
    fn upto(&self, t: u64) -> Option<usize> {
        self.0.last().filter(|l| l.slot >= t)?;
        self.0.partition_point(|a| a.slot <= t).checked_sub(1)
    }

    /// The slots, in their order.
    pub fn iter(&self) -> impl Iterator<Item = &LightClientSlotAnchor> {
        self.0.iter()
    }

    /// The first slot and the last, where there is one.
    pub fn span(&self) -> Option<(u64, u64)> {
        Some((self.0.first()?.slot, self.0.last()?.slot))
    }

    /// As a receiver keeps them. Whoever reads them back has them as its own.
    pub fn write(&self, b: &mut Vec<u8>) {
        b.extend((self.0.len() as u32).to_le_bytes());
        for a in &self.0 {
            let x = a.to_bytes();
            b.extend((x.len() as u32).to_le_bytes());
            b.extend(x);
        }
    }

    pub fn read(b: &mut &[u8]) -> Option<Self> {
        let mut all = Slots::default();
        for _ in 0..u32::from_le_bytes(take(b, 4)?.try_into().ok()?) {
            let n = u32::from_le_bytes(take(b, 4)?.try_into().ok()?) as usize;
            all.push(LightClientSlotAnchor::from_bytes(take(b, n)?).ok()?).ok()?;
        }
        Some(all)
    }
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (x, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(x)
}

/// Authenticated `(block_hash, state_root)` pair of an Ethereum block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockAnchor {
    pub hash: [u8; 32],
    pub state_root: [u8; 32],
}

/// Authenticated block hashes and state roots of consecutive blocks of an Ethereum chain, by number.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Blocks(BTreeMap<u64, BlockAnchor>);

impl Blocks {
    /// Look up the authenticated `(block_hash, state_root)` anchor at `block_number`.
    pub fn block(&self, block_number: u64) -> Option<&BlockAnchor> {
        self.0.get(&block_number)
    }

    /// Look up the anchored execution block hash at `block_number`.
    pub fn block_hash(&self, block_number: u64) -> Option<&[u8; 32]> {
        self.0.get(&block_number).map(|b| &b.hash)
    }

    /// Look up the anchored execution state root at `block_number`.
    pub fn state_root(&self, block_number: u64) -> Option<&[u8; 32]> {
        self.0.get(&block_number).map(|b| &b.state_root)
    }

    /// How many followed blocks have a number strictly greater than `block_number`.
    pub fn count_above(&self, block_number: u64) -> usize {
        self.0.range((std::ops::Bound::Excluded(block_number), std::ops::Bound::Unbounded)).count()
    }

    /// Validate a contiguous chain of `headers` under `head` against already-followed blocks without mutating `self`.
    pub fn parse_chain(&self, head: &[u8; 32], headers: &[Vec<u8>]) -> Result<Option<(Vec<(u64, BlockAnchor)>, Header)>, String> {
        let (mut hash, mut child, mut all): ([u8; 32], Option<Header>, Vec<(u64, BlockAnchor)>) = (*head, None, Vec::with_capacity(headers.len()));
        for raw in headers {
            let h = header(raw, &hash)?;
            let anchor = BlockAnchor { hash, state_root: h.state };
            if child.is_some_and(|c| h.number.checked_add(1) != Some(c.number))
                || self.0.get(&h.number).is_some_and(|prev| *prev != anchor)
            {
                return Err("a header of another chain".into());
            }
            all.push((h.number, anchor));
            (hash, child) = (h.parent, Some(h));
        }
        Ok(child.map(|last| (all, last)))
    }

    /// Insert previously validated block anchors from [`Self::parse_chain`].
    pub fn insert_parsed(&mut self, entries: Vec<(u64, BlockAnchor)>) {
        self.0.extend(entries);
    }

    /// The blocks under the final block `head`: its header, its parent's and so on.
    pub fn follow(&mut self, head: &[u8; 32], headers: &[Vec<u8>]) -> Result<(), String> {
        self.follow_to(head, headers).map(drop)
    }

    /// The same, and the last of the headers: the block before it has the hash that it names for its parent, and the number before its own. Nothing is kept of headers that are refused.
    pub fn follow_to(&mut self, head: &[u8; 32], headers: &[Vec<u8>]) -> Result<Option<Header>, String> {
        let Some((all, child)) = self.parse_chain(head, headers)? else {
            return Ok(None);
        };
        self.insert_parsed(all);
        Ok(Some(child))
    }

    /// Forget the lowest until at most `most` are left.
    pub fn keep(&mut self, most: usize) {
        while self.0.len() > most {
            self.0.pop_first();
        }
    }

    /// The numbers of the blocks and their state roots.
    pub fn iter(&self) -> impl Iterator<Item = (u64, &[u8; 32])> {
        self.0.iter().map(|e| (*e.0, &e.1.state_root))
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// As a receiver keeps them. Whoever reads them back has them as its own.
    pub fn write(&self, b: &mut Vec<u8>) {
        b.extend((self.0.len() as u32).to_le_bytes());
        for (n, anchor) in &self.0 {
            b.extend(n.to_le_bytes());
            b.extend(&anchor.hash);
            b.extend(&anchor.state_root);
        }
    }

    pub fn read(b: &mut &[u8]) -> Option<Self> {
        let n = u32::from_le_bytes(take(b, 4)?.try_into().ok()?);
        let one = |b: &mut &[u8]| {
            let num = u64::from_le_bytes(take(b, 8)?.try_into().ok()?);
            let hash: [u8; 32] = take(b, 32)?.try_into().ok()?;
            let state_root: [u8; 32] = take(b, 32)?.try_into().ok()?;
            Some((num, BlockAnchor { hash, state_root }))
        };
        (0..n).map(|_| one(b)).collect::<Option<_>>().map(Blocks)
    }
}

// --- Evidence ---

/// A block of a state, and what shows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shown {
    /// The entries the ledger took in, its state's opening down to a record ([`Ledger::opening`]), and the two sides at each step of the feed's way.
    Ledger { feed: Feed, time: u64, inbox: u64, opening: Vec<u8>, way: Vec<[Root; 2]> },
    /// The account as slot `wrote.slot` left it, and that no slot since wrote it, up to the last that any time asked is in. It shows all times of the rule between.
    Solana { feed: Feed, wrote: Box<AccountInfoProof>, silent: Vec<SilenceProof> },
    /// The nodes of `eth_getProof`, from the root down.
    Evm { feed: Feed, time: u64, account: Vec<Vec<u8>>, storage: Vec<Vec<u8>> },
}

/// What was shown: the blocks of feeds at times (Lean `MarketRule.Shown`).
pub type Known = BTreeMap<(Feed, u64), Block>;

/// The block at the end of `way` under `x`, where `sides` are the two digests at each step (Lean `Down`).
fn down(mut x: Root, way: &[bool], sides: &[[Root; 2]]) -> Option<Root> {
    if way.len() != sides.len() {
        return None;
    }
    for (right, [l, r]) in way.iter().zip(sides) {
        if compress(l, r) != x {
            return None;
        }
        x = if *right { *r } else { *l };
    }
    Some(x)
}

fn le(b: &[u8; 32]) -> Block {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The 32 bytes of an account's data that a feed names.
fn data_at(data: &[u8], offset: u32) -> Option<Block> {
    let at = usize::try_from(offset).ok()?;
    data.get(at..at.checked_add(32)?)?.try_into().ok().map(le)
}

impl Shown {
    fn check_solana(rule: &Rule, f: &Feed, address: &[u8; 32], offset: u32, wrote: &AccountInfoProof, silent: &[SilenceProof], slots: &Slots, known: &mut Known) -> Result<(), String> {
        let first = slots.upto(wrote.slot).filter(|&i| slots.0[i].slot == wrote.slot)
            .ok_or("a slot that this receiver has not received")?;
        let account = wrote.verify(&slots.0[first])?;
        if account.pubkey != *address {
            return Err("another account".into());
        }
        let after = slots.0.get(first + 1..first + 1 + silent.len()).ok_or("a slot that this receiver has not received")?;
        for (s, a) in silent.iter().zip(after) {
            if s.address != *address {
                return Err("another account".into());
            }
            s.verify(a)?;
        }
        let x = data_at(&account.data, offset).ok_or("the account has no such bytes")?;
        let last = slots.0[first + silent.len()].slot;
        for p in rule.paths().into_iter().filter(|p| p.feed == *f) {
            let w = p.window;
            if w.every == 0 {
                return Err("zero sample interval".into());
            }
            let begin = wrote.slot.saturating_sub(w.start).div_ceil(w.every);
            for i in begin..u64::from(w.count) {
                let t = i.checked_mul(w.every).and_then(|d| w.start.checked_add(d)).ok_or("sample time overflow")?;
                if t > last {
                    break;
                }
                known.insert((f.clone(), t), x);
            }
        }
        Ok(())
    }

    fn check_evm(f: &Feed, at: &[u8; 20], slot: &[u8; 32], time: u64, account: &[Vec<u8>], storage: &[Vec<u8>], blocks: &Blocks, known: &mut Known) -> Result<(), String> {
        let root = blocks.state_root(time).ok_or("a block that this receiver does not have")?;
        let mut word = storage_word(root, at, slot, account, storage)?;
        word.reverse();
        known.insert((f.clone(), time), le(&word));
        Ok(())
    }

    /// Check it by what the receiver has followed, and add what it shows of what `rule` asks. `here`: the market's own ledger.
    fn check(&self, rule: &Rule, here: &Root, seen: &Seen, known: &mut Known) -> Result<(), String> {
        match self {
            Shown::Ledger { feed: f @ Feed::Ledger { inst, key, block, way: turns }, time, inbox, opening, way } => {
                let of = if *inst == Feed::HERE { here } else { inst };
                let root = seen.ledgers.get(of).and_then(|s| s.at(*time)).ok_or("a slot of a ledger that this receiver has not seen settled")?;
                let mut r = Reader(opening);
                let record = wind_out::account(&wide(root)[..], *inbox, &mut r).map_err(|_| "not a record under the ledger's root")?;
                if !r.0.is_empty() || record[0] != *key {
                    return Err("the record of another account".into());
                }
                let x = record.get(usize::from(*block)).and_then(|x| down(*x, turns, way)).ok_or("not the feed's place in the record")?;
                known.insert((f.clone(), *time), x);
            }
            Shown::Solana { feed: f @ Feed::Solana { chain, address, offset }, wrote, silent } => {
                let slots = seen.solana.get(chain).ok_or("a chain that this receiver does not follow")?;
                Self::check_solana(rule, f, address, *offset, wrote, silent, slots, known)?;
            }
            Shown::Evm { feed: f @ Feed::Evm { chain, account: at, slot }, time, account, storage } => {
                let blocks = seen.evm.get(chain).ok_or("a block that this receiver does not have")?;
                Self::check_evm(f, at, slot, *time, account, storage, blocks, known)?;
            }
            _ => return Err("evidence of another kind than its feed".into()),
        }
        Ok(())
    }

    fn time(&self) -> Option<(&Feed, u64)> {
        match self {
            Shown::Ledger { feed, time, .. } | Shown::Evm { feed, time, .. } => Some((feed, *time)),
            Shown::Solana { .. } => None,
        }
    }

    /// What this alone shows of what `rule` asks, for whoever has `seen` this much: the blocks of its feed at the times that it shows. `Err` where it is not so, where the receiver has not
    /// followed the chain so far, and where the rule asks nothing of it.
    pub fn shows(&self, rule: &Rule, here: &Root, seen: &Seen) -> Result<Known, String> {
        if self.time().is_some_and(|(f, t)| !rule.asks(f, t)) {
            return Err("evidence that the rule does not ask".into());
        }
        let mut known = Known::new();
        self.check(rule, here, seen, &mut known)?;
        if known.is_empty() { Err("evidence that the rule does not ask".into()) } else { Ok(known) }
    }

    /// Check an EVM proof directly against `blocks` without cloning them into a [`Seen`].
    pub fn shows_evm(&self, rule: &Rule, blocks: &Blocks) -> Result<Known, String> {
        let Shown::Evm { feed: f @ Feed::Evm { account: at, slot, .. }, time, account, storage } = self else {
            return Err("evidence of another kind than its feed".into());
        };
        if !rule.asks(f, *time) {
            return Err("evidence that the rule does not ask".into());
        }
        let mut known = Known::new();
        Self::check_evm(f, at, slot, *time, account, storage, blocks, &mut known)?;
        if known.is_empty() { Err("evidence that the rule does not ask".into()) } else { Ok(known) }
    }

    /// Check a Solana proof directly against `slots` without cloning them into a [`Seen`].
    pub fn shows_solana(&self, rule: &Rule, slots: &Slots) -> Result<Known, String> {
        let Shown::Solana { feed: f @ Feed::Solana { address, offset, .. }, wrote, silent } = self else {
            return Err("evidence of another kind than its feed".into());
        };
        let mut known = Known::new();
        Self::check_solana(rule, f, address, *offset, wrote, silent, slots, &mut known)?;
        if known.is_empty() { Err("evidence that the rule does not ask".into()) } else { Ok(known) }
    }

    /// The feed that it is of.
    pub fn feed(&self) -> &Feed {
        match self {
            Shown::Ledger { feed, .. } | Shown::Evm { feed, .. } | Shown::Solana { feed, .. } => feed,
        }
    }
}

/// The number that the `rule` of a market in the ledger `here` comes to by what is shown, each checked against what the receiver has seen. `Err` where something shown is not so, or it is not enough.
pub fn number(rule: &Rule, shown: &[Shown], here: &Root, seen: &Seen) -> Result<u64, String> {
    let mut known = Known::new();
    for s in shown {
        // Nobody pays for evidence that no path asks.
        if s.time().is_some_and(|(f, t)| !rule.asks(f, t) || known.contains_key(&(f.clone(), t))) {
            return Err("evidence that the rule does not ask".into());
        }
        s.check(rule, here, seen, &mut known)?;
    }
    rule.eval(&|f, t| known.get(&(f.clone(), t)).copied()).ok_or_else(|| "not enough to say the market's number".into())
}

/// The evidence of a ledger's feed at `time`, from the ledger as it then stood. `below` is what its owner knows of the hashes under the block that the feed begins at: the two sides of a digest.
pub fn show_ledger(feed: &Feed, time: u64, then: &Ledger, below: &dyn Fn(&Root) -> Option<[Root; 2]>) -> Option<Shown> {
    let Feed::Ledger { key, block, way: turns, .. } = feed else { return None };
    let opening = then.opening(key)?;
    // The record is after the roots of the done transactions and of the registry, and four words.
    let at = 96 + 32 * usize::from(*block);
    let mut x: Root = le(opening.get(at..at + 32)?.try_into().ok()?);
    let mut way = Vec::with_capacity(turns.len());
    for right in turns {
        let sides = below(&x)?;
        way.push(sides);
        x = sides[usize::from(*right)];
    }
    Some(Shown::Ledger { feed: feed.clone(), time, inbox: then.inbox, opening, way })
}

// --- Bytes ---

impl Shown {
    pub fn write(&self, b: &mut Vec<u8>) {
        let part = |b: &mut Vec<u8>, x: &[u8]| {
            b.extend((x.len() as u32).to_le_bytes());
            b.extend(x);
        };
        let nodes = |b: &mut Vec<u8>, l: &[Vec<u8>]| {
            b.push(l.len() as u8);
            l.iter().for_each(|n| part(b, n));
        };
        match self {
            Shown::Ledger { feed, time, inbox, opening, way } => {
                b.push(0);
                feed.write(b);
                b.extend([*time, *inbox].map(u64::to_le_bytes).as_flattened());
                part(b, opening);
                b.push(way.len() as u8);
                b.extend(way.as_flattened().as_flattened().iter().flat_map(|w| w.to_le_bytes()));
            }
            Shown::Solana { feed, wrote, silent } => {
                b.push(1);
                feed.write(b);
                part(b, &wrote.to_bytes());
                b.extend((silent.len() as u32).to_le_bytes());
                silent.iter().for_each(|s| part(b, &s.to_bytes()));
            }
            Shown::Evm { feed, time, account, storage } => {
                b.push(2);
                feed.write(b);
                b.extend(time.to_le_bytes());
                nodes(b, account);
                nodes(b, storage);
            }
        }
    }

    pub fn read(b: &mut &[u8]) -> Option<Self> {
        let u32_ = |b: &mut &[u8]| Some(u32::from_le_bytes(take(b, 4)?.try_into().ok()?));
        let u64_ = |b: &mut &[u8]| Some(u64::from_le_bytes(take(b, 8)?.try_into().ok()?));
        let part = |b: &mut &[u8]| {
            let n = u32_(b)? as usize;
            take(b, n).map(<[u8]>::to_vec)
        };
        let nodes = |b: &mut &[u8]| (0..take(b, 1)?[0]).map(|_| part(b)).collect::<Option<Vec<_>>>();
        let kind = take(b, 1)?[0];
        let feed = Feed::read(b)?;
        Some(match kind {
            0 => {
                let (time, inbox, opening, n) = (u64_(b)?, u64_(b)?, part(b)?, take(b, 1)?[0]);
                let side = |b: &mut &[u8]| Some(le(take(b, 32)?.try_into().ok()?));
                Shown::Ledger { feed, time, inbox, opening, way: (0..n).map(|_| Some([side(b)?, side(b)?])).collect::<Option<_>>()? }
            }
            1 => {
                let (wrote, n) = (Box::new(AccountInfoProof::from_bytes(&part(b)?).ok()?), u32_(b)?);
                Shown::Solana { feed, wrote, silent: (0..n).map(|_| SilenceProof::from_bytes(&part(b)?).ok()).collect::<Option<_>>()? }
            }
            2 => Shown::Evm { feed, time: u64_(b)?, account: nodes(b)?, storage: nodes(b)? },
            _ => return None,
        })
    }
}

#[cfg(test)]
#[path = "market_evidence_tests.rs"]
pub(super) mod tests;
