// SPDX-License-Identifier: AGPL-3.0-or-later
//! Slot encryption for the rounds of a SolanaSquared committee, with its fees in lamports.
//!
//! **What an order is sealed to** ([`batch_id`]). The round `(instance, epoch, seq, round)` and the root of the batch
//! before, whose reservations are the round's tickets: a payer knows both before it seals. A proposal of another
//! round, or over another history, has another identity, and the members' challenges for the two agree at no more
//! than [`ChallengeCode::max_agreement`](super::ChallengeCode::max_agreement) of them. A member releases one key for
//! one pair, for the batch it holds the lock of (`blind_seq`, Lean `one_lock_per_seq`). So of the keys for any other
//! identity there are the corrupt members' and those few, and [`SlotBlindCommittee::seals_twins`] says whether that
//! is short of opening an order (Lean `twin_block_stays_sealed`).
//!
//! One pair serves every order of an identity. An order sealed to the locked identity that the batch left out is
//! opened by the batch's keys like the rest; `blind_seq`'s key for each ticket keeps such an order shut, at 145 kB
//! an order where this is 2.6 kB.
//!
//! **What an order pays** ([`settle_slot_keyset_fees`]). Beside its fee it reserves the price of one key set
//! ([`SlotBlindCommittee::reservation`]). An order opens when a tape makes its ciphertext again, and then it gets all
//! of the reservation back; the orders that do not open pay for the batch's one key set between them, however many
//! they are. An order that opens to bytes sealed for another ticket or payer is no order ([`SlotBatchOpening`]): it
//! needed no key set, and its reservation comes back like any opened order's.
//!
//! **In a [`BlindBatch`](super::super::blind_seq::BlindBatch)** ([`SlotBlindCommittee::key_part`], [`SlotBlindCommittee::read`]). There a
//! payer reserves nothing: its account is kept still until the batch, and it has signed two fees for one nonce, of which the void one has the
//! price of the whole key set on top. The ledger takes the one that the opening calls for. So an order that opens pays for no key set,
//! and each one that does not pays for a whole one, where [`settle_slot_keyset_fees`] would have them share it: nobody can sign ahead for a
//! share that depends on how many others spoil theirs.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use super::super::Digest;
use super::super::blind_seq::{Lane, SealedOrder, SlotRules};
use super::super::economics::Prices;
use super::super::evidence::Address;
use super::{
    Admitted, BatchTracker, Committee, DirFreeError, DirectoryFreeWitness, Epoch, EpochTree, Error, FullRelease, Hash, Invalid, KeyPart, Mode, Registration, Release,
    Settled, Setup, SilentColumn, SlotSpec, build_directory_free_witness, cipher, dirfree, read, settle, xof,
};

/// The identity that the orders of `lane` are sealed to, over the batch before with root `anchor`.
pub fn batch_id(lane: &Lane, anchor: &Digest) -> Hash {
    read(&mut xof(&[b"solana-squared.slot-encrypt.batch/v1", &lane.bytes(), anchor]))
}

/// What an order's plaintext begins with: its identity, ticket and payer. A ciphertext under another ticket or payer
/// opens to no order.
fn bound(id: &Hash, ticket: u32, payer: &Address) -> Hash {
    read(&mut xof(&[b"solana-squared.slot-encrypt.order/v1", id, &ticket.to_le_bytes(), payer]))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotBlindError {
    Keys(Error),
    /// The order's ticket, and why the batch may not have it.
    Order(u32, &'static str),
    Batch(DirFreeError),
    Part(Invalid),
}

impl From<Error> for SlotBlindError {
    fn from(e: Error) -> Self {
        SlotBlindError::Keys(e)
    }
}

/// An order as the sequencer gets it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotSealedOrder {
    pub ticket: u32,
    pub payer: Address,
    pub ciphertext: Vec<u8>,
    /// Lamports set aside for a key set, beside the order's fee.
    pub reserved: u64,
}

/// What a verifier makes of a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotBatchOpening {
    /// By ticket: the order's plaintext. `None` where the order is void, or opens to bytes sealed for another ticket
    /// or payer.
    pub orders: Vec<(u32, Option<Vec<u8>>)>,
    /// By ticket: what its reservation came to.
    pub fees: BTreeMap<u32, Settled>,
}

/// What a locked batch's key part makes of an order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotOpening {
    Order(Vec<u8>),
    /// It opens, to bytes that were sealed for another ticket or payer.
    Another,
    /// No tape makes this ciphertext.
    Void,
}

/// Bytes of a plaintext's binding, and of a ciphertext's tag.
const FRAME: usize = 32 + 16;

/// The orders' tickets and ciphertexts, where the tickets ascend.
fn listed(orders: &[SlotSealedOrder]) -> Result<Vec<(u32, &[u8])>, SlotBlindError> {
    match orders.windows(2).find(|w| w[0].ticket >= w[1].ticket) {
        Some(w) => Err(SlotBlindError::Order(w[1].ticket, "the orders' tickets")),
        None => Ok(orders.iter().map(|o| (o.ticket, &o.ciphertext[..])).collect()),
    }
}

fn spec(lane: &Lane, anchor: &Digest, t: usize, mode: Mode) -> SlotSpec {
    SlotSpec { slot: lane.seq, t, mode, id: batch_id(lane, anchor) }
}

/// A committee's admitted keys of an epoch, as senders and builders hold them.
pub struct SlotBlindCommittee {
    setup: Arc<Setup>,
    epoch: Epoch,
    threshold: usize,
    mode: Mode,
    admitted: Vec<Admitted>,
    /// Made when somebody asks for a root or a column: a member's takes half a gigabyte of hashing.
    trees: OnceLock<Vec<EpochTree>>,
}

impl SlotBlindCommittee {
    /// Admit the members' registrations for `epoch`, in the roster's order. `threshold` of them open an order.
    pub fn new(setup: Arc<Setup>, epoch: Epoch, threshold: usize, mode: Mode, registrations: &[Registration]) -> Result<Self, Error> {
        let admitted = registrations.iter().enumerate().map(|(i, r)| setup.admit(&epoch, i, r)).collect::<Result<Vec<_>, _>>()?;
        Self::from_admitted(setup, threshold, mode, admitted)
    }

    /// The committee of members admitted before, in the roster's order and of one epoch.
    pub fn from_admitted(setup: Arc<Setup>, threshold: usize, mode: Mode, admitted: Vec<Admitted>) -> Result<Self, Error> {
        let epoch = admitted.first().ok_or(Error::Parameters)?.epoch();
        setup.committee_for_batch(epoch.first_slot, 0, &admitted, threshold, mode)?;
        Ok(SlotBlindCommittee { setup, epoch, threshold, mode, admitted, trees: OnceLock::new() })
    }

    /// The members' trees, each made on a thread of its own.
    fn trees(&self) -> &[EpochTree] {
        self.trees.get_or_init(|| {
            std::thread::scope(|s| {
                let work: Vec<_> = self.admitted.iter().map(|a| s.spawn(|| EpochTree::new(&self.setup, a))).collect();
                work.into_iter().map(|w| w.join().expect("a member's tree")).collect()
            })
        })
    }

    /// The members' roots of the epoch: all a verifier holds of their keys.
    pub fn roots(&self) -> Vec<Hash> {
        self.trees().iter().map(EpochTree::root).collect()
    }

    /// A verifier's state at the start of the epoch.
    pub fn verifier(&self) -> Result<SlotVerifier, DirFreeError> {
        Ok(SlotVerifier { tracker: BatchTracker::new(self.roots(), self.epoch.slots)?, threshold: self.threshold, mode: self.mode })
    }

    /// Whether `corrupt` members, with every key the others release for the batch they lock, are short of an order
    /// sealed to any other identity.
    pub fn seals_twins(&self, corrupt: usize) -> bool {
        corrupt + self.setup.code.max_agreement() <= self.mode.sealed_shares(self.threshold)
    }

    /// Lamports an order sets aside for a key set.
    pub fn reservation(&self, prices: &Prices) -> u64 {
        (self.setup.key_set_len(self.threshold) as u64).saturating_mul(prices.byte)
    }

    /// The keys of the `batch`-th batch of the epoch that has orders, for `lane`.
    fn committee(&self, lane: &Lane, batch: usize) -> Result<Committee<'_>, Error> {
        self.setup.committee_for_batch(lane.seq, batch, &self.admitted, self.threshold, self.mode)
    }

    /// Seal `plaintext` as the order of `ticket` in `lane`, over the batch before with root `anchor`. `batch` is how
    /// many batches of the epoch had orders before it.
    pub fn seal(&self, lane: &Lane, anchor: &Digest, batch: usize, ticket: u32, payer: &Address, prices: &Prices, plaintext: &[u8]) -> Result<SlotSealedOrder, Error> {
        let id = batch_id(lane, anchor);
        let framed = [&bound(&id, ticket, payer)[..], plaintext].concat();
        let ciphertext = self.committee(lane, batch)?.encrypt(&id, &framed)?;
        Ok(SlotSealedOrder { ticket, payer: *payer, ciphertext, reserved: self.reservation(prices) })
    }

    /// What a batch is checked by before it is opened.
    pub fn rules(&self) -> SlotRules {
        SlotRules { overhead: cipher::header_len_for(&self.setup, self.mode) + FRAME, pairs: self.epoch.slots as u32 }
    }

    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// Whether `r` is its member's key for the batch of `lane` over `anchor`.
    pub fn release_ok(&self, lane: &Lane, anchor: &Digest, pair: u32, r: &Release) -> bool {
        self.committee(lane, pair as usize).is_ok_and(|c| c.check(&batch_id(lane, anchor), r).is_ok())
    }

    /// The key part of a locked batch's `orders`, from `threshold` releases or more: a tape for each that opens, and one key set where one does not.
    pub fn key_part(&self, lane: &Lane, anchor: &Digest, pair: u32, orders: &[&SealedOrder], releases: &[Release]) -> Result<KeyPart, SlotBlindError> {
        let cts: Vec<(u32, &[u8])> = orders.iter().map(|o| (o.ticket, &o.ciphertext[..])).collect();
        Ok(self.committee(lane, pair as usize)?.key_part(&batch_id(lane, anchor), &cts, releases)?)
    }

    /// What `part` makes of `orders`, or why it is not their key part. Everybody who checks one reads the same.
    pub fn read(&self, lane: &Lane, anchor: &Digest, pair: u32, orders: &[&SealedOrder], part: &KeyPart) -> Result<Vec<SlotOpening>, SlotBlindError> {
        let id = batch_id(lane, anchor);
        let cts: Vec<(u32, &[u8])> = orders.iter().map(|o| (o.ticket, &o.ciphertext[..])).collect();
        let opened = self.committee(lane, pair as usize)?.check_key_part(&id, &cts, part).map_err(SlotBlindError::Part)?;
        let of = |(o, (ticket, raw)): (&&SealedOrder, (u32, Option<Vec<u8>>))| match raw {
            None => SlotOpening::Void,
            Some(r) => r.strip_prefix(&bound(&id, ticket, &o.payer)[..]).map_or(SlotOpening::Another, |p| SlotOpening::Order(p.to_vec())),
        };
        Ok(orders.iter().zip(opened).map(of).collect())
    }

    /// Every member's public key for the batch of `lane` over `anchor`, each with its path to the member's root: what a sender needs that
    /// has the roots alone ([`seal_by_columns`]).
    pub fn columns(&self, lane: &Lane, anchor: &Digest, pair: u32) -> Result<Vec<SilentColumn>, Error> {
        let id = batch_id(lane, anchor);
        self.trees().iter().map(|t| t.open_silent_column(&self.setup, pair as usize, &id)).collect()
    }

    /// The builder's opening of the batch that `lane` locked with `orders`, from the members' releases for its
    /// identity. Nothing for a batch without orders.
    pub fn open(&self, lane: &Lane, anchor: &Digest, batch: usize, orders: &[SlotSealedOrder], releases: &[FullRelease]) -> Result<DirectoryFreeWitness, SlotBlindError> {
        let cts = listed(orders)?;
        let spec = spec(lane, anchor, self.threshold, self.mode);
        Ok(build_directory_free_witness(&self.setup, self.trees(), &self.admitted, batch, &spec, &cts, releases)?)
    }
}

/// [`SlotBlindCommittee::seal`] for a sender that has the members' `roots` and no pair of theirs: the ciphertext of `payer`'s order, to the
/// `columns` that anybody gave it.
#[allow(clippy::too_many_arguments)]
pub fn seal_by_columns(
    setup: &Setup, roots: &[Hash], epoch_slots: usize, (threshold, mode): (usize, Mode), lane: &Lane, anchor: &Digest, pair: u32, columns: &[SilentColumn],
    ticket: u32, payer: &Address, plaintext: &[u8],
) -> Result<Vec<u8>, SlotBlindError> {
    let spec = spec(lane, anchor, threshold, mode);
    let keys = dirfree::public_keys(setup, roots, epoch_slots, &spec.id, pair as usize, columns).map_err(SlotBlindError::Batch)?;
    let mut tape = vec![0; cipher::tape_len_for(threshold, mode)];
    super::entropy(&mut tape)?;
    let framed = [&bound(&spec.id, ticket, payer)[..], plaintext].concat();
    Ok(cipher::BlockCtx::new(setup, spec.slot, threshold, mode, spec.id, &keys).seal(&framed, &tape)?)
}

/// What a verifier holds of a committee's epoch: the members' roots, and how many of their pairs are used.
#[derive(Clone, Debug)]
pub struct SlotVerifier {
    tracker: BatchTracker,
    threshold: usize,
    mode: Mode,
}

impl SlotVerifier {
    /// Bytes held of the members' keys: 32 a member.
    pub fn key_bytes_held(&self) -> usize {
        self.tracker.state_bytes()
    }

    /// Batches of the epoch that had orders.
    pub fn consumed_batches(&self) -> usize {
        self.tracker.consumed_batches()
    }

    /// Check the opening of the batch that `lane` locked with `orders`, and settle the orders' reservations. The
    /// verifier moves to the next pair exactly when the batch has orders and is accepted.
    pub fn verify(&mut self, setup: &Setup, lane: &Lane, anchor: &Digest, orders: &[SlotSealedOrder], prices: &Prices, witness: &DirectoryFreeWitness) -> Result<SlotBatchOpening, SlotBlindError> {
        let cts = listed(orders)?;
        let release_bytes = setup.release_entry_len();
        let reserved = (setup.key_set_len(self.threshold) as u64).saturating_mul(prices.byte);
        if let Some(o) = orders.iter().find(|o| o.reserved != reserved) {
            return Err(SlotBlindError::Order(o.ticket, "the key-set reservation"));
        }
        let spec = spec(lane, anchor, self.threshold, self.mode);
        let opened = self.tracker.verify_slot(setup, &spec, &cts, witness).map_err(SlotBlindError::Batch)?;
        let fees = match witness {
            DirectoryFreeWitness::Empty => BTreeMap::new(),
            DirectoryFreeWitness::Active { part, .. } => settle_slot_keyset_fees(part, prices, release_bytes, self.threshold),
        };
        let unframe = |(o, (ticket, raw)): (&SlotSealedOrder, (u32, Option<Vec<u8>>))| {
            let tag = bound(&spec.id, ticket, &o.payer);
            (ticket, raw.and_then(|r| r.strip_prefix(&tag[..]).map(<[u8]>::to_vec)))
        };
        Ok(SlotBatchOpening { orders: orders.iter().zip(opened).map(unframe).collect(), fees })
    }
}

/// Settle the reservations of a checked key part's orders: each set aside the price of `t` releases of
/// `release_bytes` bytes, and the key set, where there is one, is paid by the void orders.
pub fn settle_slot_keyset_fees(part: &KeyPart, prices: &Prices, release_bytes: usize, t: usize) -> BTreeMap<u32, Settled> {
    let price = |bytes: usize| (bytes as u64).saturating_mul(prices.byte);
    let cost = if part.keys.is_some() { price(2 + part.key_set_len()) } else { 0 };
    settle(part, price(2 + t * release_bytes), cost)
}
