// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a receiver takes as knowledge of a chain's state, for a market's rule ([`super::market_rule`]).
//!
//! A receiver follows chains by itself ([`Seen`]): the roots of ledgers that it settled, the slots of Solana whose receipts it received, the blocks under a head of Ethereum that is final.
//! Evidence ([`Shown`]) opens a block of a state under one of those, and nobody signs it. So whoever has the state resolves a market, and all come to one number:
//!
//! * **a ledger** (Lean `PanZk.Zkvm.MarketEvidence`): a record of the state under its root ([`dsig_solana_wire::wind_out::account`]), and a way down from one of its blocks, to a word of
//!   what the account's commitment is of. The state at a slot is that after its last batch, so a slot is read when a later one is settled;
//! * **Solana** (Lean `Solana.MarketAccount`): the account as the last slot that wrote it left it, opened in that slot's bank step, and for every slot since that it wrote no such account;
//! * **Ethereum** (Lean `Solana.MarketAccount`, `Dreggference.Finality.MarketBridge`, `Dreggference.Evm.MarketEvidence`): an execution state root anchored by a finalized Beacon / `EthStep` light-client store (or RLP header ancestry), a path in the state trie, and one in the account's storage.

use std::collections::BTreeMap;

use dreggference_wire::solana_fill::evidence::state::{Header, header, storage_word};
use dsig_solana_wire::claim_run::Reader;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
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
#[derive(Clone, Debug, Default)]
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
}

/// Number of public I/O words of `Dreggference.Finality.EthStep.stepCircuit` (`List.range 92`).
pub const ETH_STEP_PUB_IO_WORDS: usize = 92;

/// Start index of `sOut.stateRoot` (`sOut = 58`, `srootG sOut = 67..75`, 8 big-endian `u32` words) in `EthStep` public I/O.
pub const ETH_STEP_OUT_STATE_ROOT_OFFSET: usize = 67;

/// Extract the finalized 32-byte execution `stateRoot` from a verified `EthStep` 92-word public I/O vector (`EthStep.be32`).
pub fn eth_step_out_state_root(step_pub_io: &[u64]) -> Result<[u8; 32], String> {
    if step_pub_io.len() != ETH_STEP_PUB_IO_WORDS {
        return Err("unexpected EthStep public I/O length".into());
    }
    let mut out = [0u8; 32];
    for (i, &w) in step_pub_io[ETH_STEP_OUT_STATE_ROOT_OFFSET..ETH_STEP_OUT_STATE_ROOT_OFFSET + 8].iter().enumerate() {
        let limb = u32::try_from(w).map_err(|_| "EthStep stateRoot word exceeds u32")?;
        out[4 * i..4 * i + 4].copy_from_slice(&limb.to_be_bytes());
    }
    Ok(out)
}

/// State roots of consecutive blocks of an Ethereum chain, by number.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Blocks(BTreeMap<u64, [u8; 32]>);

impl Blocks {
    /// Look up the anchored execution state root at `block_number`.
    pub fn state_root(&self, block_number: u64) -> Option<&[u8; 32]> {
        self.0.get(&block_number)
    }

    /// Anchor a finalized execution `state_root` directly at `block_number` (e.g. from `LightHeader.execution` / `MarketBridge.followedWithBeacon`).
    pub fn anchor_state_root(&mut self, block_number: u64, state_root: [u8; 32]) -> Result<(), String> {
        if self.0.get(&block_number).is_some_and(|r| *r != state_root) {
            return Err("conflicting finalized state root for block".into());
        }
        self.0.insert(block_number, state_root);
        Ok(())
    }

    /// Anchor `tip_header` against a Beacon-finalized execution `expected_state_root` and walk contiguous `parent_headers` backwards.
    pub fn follow_from_state_root(
        &mut self,
        expected_state_root: &[u8; 32],
        tip_header: &[u8],
        parent_headers: &[Vec<u8>],
    ) -> Result<u64, String> {
        let tip_hash = HostKeccak256.keccak256(tip_header);
        let tip = header(tip_header, &tip_hash)?;
        if tip.state != *expected_state_root {
            return Err("header state root does not match finalized Beacon state root".into());
        }
        self.anchor_state_root(tip.number, tip.state)?;
        let (mut hash, mut child) = (tip.parent, tip);
        for raw in parent_headers {
            let h = header(raw, &hash)?;
            if h.number.checked_add(1) != Some(child.number) {
                return Err("a header of another chain".into());
            }
            self.anchor_state_root(h.number, h.state)?;
            (hash, child) = (h.parent, h);
        }
        Ok(tip.number)
    }

    /// Anchor `tip_header` (and optional `parent_headers`) directly from a verified 92-word `EthStep` public I/O vector.
    pub fn anchor_eth_step_io(
        &mut self,
        step_pub_io: &[u64],
        tip_header: &[u8],
        parent_headers: &[Vec<u8>],
    ) -> Result<u64, String> {
        let sr = eth_step_out_state_root(step_pub_io)?;
        self.follow_from_state_root(&sr, tip_header, parent_headers)
    }

    /// The blocks under the final block `head`: its header, its parent's and so on.
    pub fn follow(&mut self, head: &[u8; 32], headers: &[Vec<u8>]) -> Result<(), String> {
        let (mut hash, mut child): ([u8; 32], Option<Header>) = (*head, None);
        for raw in headers {
            let h = header(raw, &hash)?;
            if child.is_some_and(|c| h.number.checked_add(1) != Some(c.number)) || self.0.get(&h.number).is_some_and(|r| *r != h.state) {
                return Err("a header of another chain".into());
            }
            self.0.insert(h.number, h.state);
            (hash, child) = (h.parent, Some(h));
        }
        Ok(())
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
                let first = slots.0.iter().position(|a| a.slot == wrote.slot).ok_or("a slot that this receiver has not received")?;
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
                let x = data_at(&account.data, *offset).ok_or("the account has no such bytes")?;
                let times = rule.paths().into_iter().filter(|p| p.feed == *f).flat_map(|p| p.window.times());
                known.extend(times.filter(|t| slots.upto(*t).is_some_and(|i| (first..=first + silent.len()).contains(&i))).map(|t| ((f.clone(), t), x)));
            }
            Shown::Evm { feed: f @ Feed::Evm { chain, account: at, slot }, time, account, storage } => {
                let root = seen.evm.get(chain).and_then(|b| b.0.get(time)).ok_or("a block that this receiver does not have")?;
                let mut word = storage_word(root, at, slot, account, storage)?;
                word.reverse();
                known.insert((f.clone(), *time), le(&word));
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
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (x, rest) = b.split_at_checked(n)?;
            *b = rest;
            Some(x)
        }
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
