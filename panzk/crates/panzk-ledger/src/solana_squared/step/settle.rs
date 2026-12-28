// SPDX-License-Identifier: AGPL-3.0-or-later
//! A proved batch as its operator hands it on: to the committee that certifies it, to L1, and to a light client.
//!
//! The published data of a batch ([`Batch::published`]) is its run's advice. Whoever holds it and the root before can run the
//! batch again and has every record the batch touched, so a committee member that finds the advice to be this batch's
//! ([`Settled::verify`]) knows the batch is not withheld. A light client ([`light_verify`]) follows the committees from its
//! anchor, takes a certified header, samples the data under its 144 bytes and opens one account under the header's state.

use dsig_solana_wire::ledger_run::{Crossing, bytes};
use dsig_solana_wire::bridge_vault::{self as l1, Handoff, Header};
use dsig_solana_wire::keccak::HostKeccak256;

use super::super::batch::{Availability, BatchError, Place, exit_tree, light_header, publish};
use super::super::evidence::{Exit, StepChain, World};
use super::super::operator::{Certificate, Step};
use super::super::{Account, Deposit, Digest};
use super::claims::ClaimBundle;
use dsig_solana_wire::places::{TREES, found, place};

use super::{Batch, BatchZk, DEPTH, FUEL, Ledger, Root, ZERO, chain, narrow, record, step_book, wide};

impl Batch {
    /// The batch's data: the advice its run reads.
    pub fn published(&self) -> Vec<u8> {
        self.arena().iter().flat_map(|w| w.to_le_bytes()).collect()
    }
}

/// A batch of a vault's step ledger with all its receivers need.
#[derive(Clone, Debug)]
pub struct Settled {
    pub header: Header,
    pub batch: BatchZk,
    pub claims: ClaimBundle,
    pub deposits: Vec<Deposit>,
    pub exits: Vec<Exit>,
    /// The published data, and a sampled opening of it.
    pub data: Vec<u8>,
    pub availability: Availability,
}

/// The entries as a step ledger's digests have them.
pub fn crossings(deposits: &[Deposit]) -> Result<Vec<Crossing>, BatchError> {
    deposits.iter().map(|d| d.taken().ok_or(BatchError::Deposits)).collect()
}

/// The header of a batch that takes the ledger `pre`, whose first untaken deposit is number `inbox`, to `post`.
pub fn header_of(
    at: &Place, inbox: u64, pre: &Digest, post: &Digest, deposits: &[Crossing], exits: &[Exit], zoda: [u8; 144],
) -> Result<Header, BatchError> {
    let mut link = at.inbox_chain;
    for (i, d) in deposits.iter().enumerate() {
        link = l1::deposit_link(&HostKeccak256, &link, inbox + i as u64, d.n, &wide(&d.to), d.kind, &bytes(&d.data));
    }
    if exits.len() > l1::MAX_EXITS {
        return Err(BatchError::Exits);
    }
    Ok(Header {
        instance: at.instance,
        epoch: at.epoch,
        seq: at.seq,
        prev_state: *pre,
        post_state: *post,
        zoda,
        inbox: inbox + deposits.len() as u64,
        inbox_chain: link,
        exits_root: exit_tree(&at.instance, at.seq, exits).0,
        // Lamports alone: tokens leave from their own reserves.
        exits_total: exits.iter().try_fold(0u64, |s, e| s.checked_add(e.lamports())).ok_or(BatchError::Exits)?,
        tip: at.tip,
        trail: at.trail,
    })
}

impl Settled {
    /// Publish the data `data` of `batch`, which starts from the ledger with the commitment `pre` that had taken in `inbox` entries, and make its header.
    pub fn new(
        at: &Place, inbox: u64, pre: &Digest, batch: BatchZk, claims: ClaimBundle, deposits: Vec<Deposit>, exits: Vec<Exit>, data: Vec<u8>,
    ) -> Result<Self, BatchError> {
        let (zoda, state) = publish(&data)?;
        let header = header_of(at, inbox, pre, &wide(&batch.post), &crossings(&deposits)?, &exits, zoda)?;
        let availability = Availability::open(&header, &data, &state)?;
        Ok(Settled { header, batch, claims, deposits, exits, data, availability })
    }

    /// What a member of the committee checks before it signs the header: the batch's proof and every claim it leaves, that the
    /// header is this batch's from the state the vault at `at` is in, and that the data under the header is the batch's.
    pub fn verify(&self, world: &World, of: &StepChain, at: &Place, inbox: u64, pre: &Digest) -> Result<(), String> {
        self.verify_with_trailer(world, of, at, inbox, pre, self.data.len())
    }

    /// [`Self::verify`] of a batch that publishes more than its proof is of: `proved` bytes of the data are the run's, by the caller's own making of the batch. The header commits to all of it. A run
    /// that was given what comes after them ends at another place than the one that was proved.
    pub fn verify_with_trailer(&self, world: &World, of: &StepChain, at: &Place, inbox: u64, pre: &Digest, proved: usize) -> Result<(), String> {
        of.verify(world, pre, &wide(&self.batch.post), &self.deposits, &self.exits, &self.batch, &self.claims)?;
        let made = header_of(at, inbox, pre, &wide(&self.batch.post), &crossings(&self.deposits).map_err(|e| format!("{e:?}"))?, &self.exits, self.header.zoda);
        if made.map_err(|e| format!("{e:?}"))? != self.header {
            return Err("the header is not of this batch".into());
        }
        let root = |d: &Digest| narrow(d).ok_or("a digest of more than 32 bytes");
        let deposits = self.deposits.iter().map(|d| d.crossing().ok_or("a digest of more than 32 bytes")).collect::<Result<Vec<_>, &str>>()?;
        let exits: Vec<_> = self.exits.iter().map(|e| e.crossing()).collect();
        let (pre, inst) = (root(pre)?, of.instance());
        let words = self.data.get(..proved).ok_or("less data than the batch's run is of")?.chunks(8).map(|c| c.try_into().map(u64::from_le_bytes)).collect::<Result<Vec<_>, _>>();
        let run = step_book().execute_with_args(0, 0, 0, &inst, FUEL, pre, words.map_err(|_| "the data is not words")?);
        if run.map_err(|e| format!("the data does not run: {e:?}"))?.statement != self.batch.statement(&inst, &pre, &deposits, &exits).ok_or("a claim")? {
            return Err("the data is another batch's".into());
        }
        if self.availability.binds(&self.header, &self.data) { Ok(()) } else { Err("the header commits to other data".into()) }
    }
}

/// One account under a ledger's root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// Of each tree that the key is in, the last first ([`dsig_solana_wire::places::found`]).
    pub(super) siblings: Vec<Vec<Root>>,
    pub(super) done: Root,
    pub(super) registry: Root,
    pub(super) fees: u64,
    pub(super) inbox: u64,
    pub(super) vault: u64,
    pub(super) slot: u64,
    pub(super) bond_pool: u64,
}

impl Ledger {
    /// What shows the account at `k`.
    pub fn open(&self, k: &Root) -> Opening {
        Opening::from_records(&self.beside(), self.acc.way(k).trees.into_iter().rev().collect())
    }
}

impl Opening {
    pub(super) fn from_records(b: &dsig_solana_wire::kept::Blocks, siblings: Vec<Vec<Root>>) -> Self {
        Opening {
            siblings,
            done: b.done,
            registry: b.registry,
            fees: b.counts[0],
            inbox: b.counts[1],
            vault: b.sums[0],
            slot: b.sums[1],
            bond_pool: b.sums[2],
        }
    }

    /// Of [`Self::to_bytes`], for an account that shares no digit of its place.
    pub const BYTES: usize = 4 + 32 * (DEPTH + 2) + 40;

    /// The root of the ledger that has the account `a` at `k`; `None` when no ledger does.
    pub fn root(&self, k: &Root, a: &Account) -> Option<Root> {
        if !(1..=TREES).contains(&self.siblings.len()) || self.siblings.iter().any(|t| t.len() != DEPTH) {
            return None;
        }
        let mut next = self.siblings.iter().flatten().copied();
        let acc = found(&place(k), chain(&record(k, a)?), self.siblings.len(), || next.next().ok_or(())).ok()?;
        let first = chain(&[acc, self.done, [self.fees, self.inbox, 0, 0]]);
        Some(chain(&[first, self.registry, [self.vault, self.slot, self.bond_pool, 0]])).filter(|r| *r != ZERO)
    }

    /// The slot that the ledger was in.
    pub fn slot(&self) -> u64 {
        self.slot
    }

    pub fn byte_len(&self) -> usize {
        4 + 32 * (DEPTH * self.siblings.len() + 2) + 40
    }

    /// Canonical wire encoding of an account opening ([`Self::byte_len`] bytes).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend((self.siblings.len() as u32).to_le_bytes());
        for s in self.siblings.iter().flatten() {
            out.extend(s.iter().flat_map(|w| w.to_le_bytes()));
        }
        for r in [&self.done, &self.registry] {
            out.extend(r.iter().flat_map(|w| w.to_le_bytes()));
        }
        for v in [self.fees, self.inbox, self.vault, self.slot, self.bond_pool] {
            out.extend(v.to_le_bytes());
        }
        out
    }

    /// Decode [`Self::to_bytes`].
    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        fn take_u32(b: &mut &[u8]) -> Option<u32> {
            let (c, rest) = b.split_first_chunk::<4>()?;
            *b = rest;
            Some(u32::from_le_bytes(*c))
        }
        fn take_u64(b: &mut &[u8]) -> Option<u64> {
            let (c, rest) = b.split_first_chunk::<8>()?;
            *b = rest;
            Some(u64::from_le_bytes(*c))
        }
        fn take_root(b: &mut &[u8]) -> Option<Root> {
            Some([take_u64(b)?, take_u64(b)?, take_u64(b)?, take_u64(b)?])
        }
        let n = take_u32(&mut b)? as usize;
        if !(1..=TREES).contains(&n) {
            return None;
        }
        let siblings = (0..n).map(|_| (0..DEPTH).map(|_| take_root(&mut b)).collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?;
        let done = take_root(&mut b)?;
        let registry = take_root(&mut b)?;
        let (fees, inbox, vault, slot, bond_pool) =
            (take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?);
        b.is_empty().then_some(Opening { siblings, done, registry, fees, inbox, vault, slot, bond_pool })
    }
}

/// What shows a light client an account of a step ledger.
#[derive(Clone, Debug)]
pub struct LightProof {
    pub walk: Vec<Step>,
    pub header: Header,
    pub cert: Certificate,
    pub availability: Availability,
    pub opening: Opening,
}

/// `account` is at `key` after the batch of a certified header. The batch's proof and claims are the committee's word: a light
/// client checks neither.
pub fn light_verify(anchor: &Handoff, p: &LightProof, key: &Root, account: &Account) -> Result<(), BatchError> {
    light_header(anchor, &p.walk, &p.header, &p.cert, &p.availability)?;
    match p.opening.root(key, account) {
        Some(r) if wide(&r) == p.header.post_state => Ok(()),
        _ => Err(BatchError::Header("account")),
    }
}
