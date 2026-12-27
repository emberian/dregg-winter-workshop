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
//! an order where this is 2.6 kB ([`Mode::Ramp`]) or 3.5 kB ([`Mode::RomCompact`], which stays shut against somebody who chooses the members
//! to corrupt after the orders are sealed).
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
//!
//! The batch's part ([`SlotPart`]) has a tape for each order that opens. For those that do not it has `threshold` keys, or a proof that
//! `threshold` of the members' keys read them so, whichever is shorter ([`VoidProof`]), and never more bytes than the key set that a void
//! order pays for. Whoever checks the part opens the void orders with the keys, or checks the proof, and refuses a part that calls an order
//! void which a tape makes again ([`SuccinctError::FalseVoid`]): the void fee is taken from nobody whose order opens.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use super::super::Digest;
use super::super::blind_seq::{BlindBatch, Lane, SealedOrder, SlotRules};
use super::super::round_layer::{Binding, RoundBook, RoundLayer};
use super::super::economics::Prices;
use super::super::evidence::Address;
use super::seal::{self, bound};
use super::wire::pack;
use super::{
    Admitted, BatchTracker, BlockSpec, BlockStatement, Committee, DirFreeError, DirectoryFreeWitness, Epoch, EpochTree, Error, FullRelease, Hash, KeyPart, Mode, ProofPolicy,
    Registration, Release, Settled, Setup, SilentColumn, SlotSpec, SuccinctError, SuccinctShape, TicketVerdict, VoidProof, build_directory_free_witness, cipher, ct_digest,
    settle, succinct,
};

/// A combined ticket and slot cover. The ticket-only format is unchanged.
pub const SLOT_COVER: &[u8; 8] = b"SSQSLOT1";

/// Only the sealed layer leaves here. A failed ballot spends its round,
/// never the slot pair: the member still owes the eventual lock a release.
/// Bind to the *voted* round, compute openings for the *order's* lane.
pub fn slot_layer(book: &mut RoundBook, bind: &Binding, batch: &BlindBatch, tickets: &[u8], secrets: &[super::Secret]) -> Option<RoundLayer> {
    use zeroize::{Zeroize, Zeroizing};
    let setup = &book.keys.setup;
    if (batch.lane.instance, batch.lane.epoch, batch.lane.seq) != (setup.instance, setup.epoch, bind.seq)
        || batch.root() != bind.batch || batch.slotted().next().is_none() || secrets.is_empty() {
        return None;
    }
    let id = batch_id(&batch.lane, &batch.prev);
    // ticket length, ticket bytes and slots::encode_slot_keys.
    let mut raw = Zeroizing::new(Vec::with_capacity(16 + tickets.len() + secrets.len() * (12 + super::RANK * super::D / 2)));
    raw.extend(SLOT_COVER);
    raw.extend(u32::try_from(tickets.len()).ok()?.to_le_bytes());
    raw.extend(tickets);
    raw.extend(u32::try_from(secrets.len()).ok()?.to_le_bytes());
    for s in secrets {
        let mut k = s.opening(&id);
        raw.extend(batch.pair.to_le_bytes());
        raw.extend((k.member as u32).to_le_bytes());
        raw.extend((k.bytes.len() as u32).to_le_bytes());
        raw.extend(&k.bytes);
        k.bytes.zeroize();
    }
    book.layer(bind, &raw)
}

/// The identity that the orders of `lane` are sealed to, over the batch before with root `anchor`.
pub fn batch_id(lane: &Lane, anchor: &Digest) -> Hash {
    seal::batch_id(&lane.bytes(), anchor)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotBlindError {
    Keys(Error),
    /// The order's ticket, and why the batch may not have it.
    Order(u32, &'static str),
    Batch(DirFreeError),
    /// Why a part is not the opening of its batch's orders.
    Part(SuccinctError),
    /// The part's keys or proof are more bytes than the key set that a void order pays for.
    Long,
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

/// What a locked batch carries of its orders under slot encryption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotPart {
    /// For each order, in the batch's: the tape that makes its ciphertext again, or `None` where no tape does.
    pub tapes: Vec<Option<Vec<u8>>>,
    /// What shows that the orders without a tape have none.
    pub proof: VoidProof,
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

/// One independently checked seat. Build its tree off the voting thread
/// and keep it attached to the exact registration that was admitted.
pub struct WindowSeat {
    setup: Arc<Setup>,
    admitted: Admitted,
    tree: EpochTree,
}

impl WindowSeat {
    pub fn check(setup: Arc<Setup>, epoch: Epoch, seat: usize, posted: &Registration) -> Result<Self, Error> {
        let admitted = setup.admit(&epoch, seat, posted)?;
        let tree = EpochTree::new(&setup, &admitted);
        Ok(Self { setup, admitted, tree })
    }

    pub fn root(&self) -> Hash {
        self.tree.root()
    }
}

/// A committee's admitted keys of an epoch, as senders and builders hold them.
pub struct SlotBlindCommittee {
    setup: Arc<Setup>,
    epoch: Epoch,
    threshold: usize,
    mode: Mode,
    admitted: Vec<Admitted>,
    /// Made when somebody asks for a column, or for a root that nobody gave: a member's takes half a gigabyte of hashing.
    trees: OnceLock<Vec<EpochTree>>,
    /// The members' roots of the epoch, where the committee was told them ([`Self::with_roots`]).
    named: Option<Vec<Hash>>,
}

impl SlotBlindCommittee {
    /// Admit the members' registrations for `epoch`, in the roster's order. `threshold` of them open an order.
    pub fn new(setup: Arc<Setup>, epoch: Epoch, threshold: usize, mode: Mode, registrations: &[Registration]) -> Result<Self, Error> {
        let admitted = registrations.iter().enumerate().map(|(i, r)| setup.admit(&epoch, i, r)).collect::<Result<Vec<_>, _>>()?;
        Self::from_admitted(setup, threshold, mode, admitted)
    }

    /// The agreed, ordered subset. Preserve original member indices even
    /// for holes in the middle: each challenge is for that exact seat.
    pub fn from_window(setup: Arc<Setup>, epoch: Epoch, threshold: usize, mode: Mode, seats: Vec<WindowSeat>) -> Result<Self, Error> {
        if threshold < 16 / mode.width() || seats.len() < threshold {
            return Err(Error::Parameters);
        }
        let mut roots = vec![seal::ABSENT; setup.n];
        let (mut admitted, mut trees) = (Vec::new(), Vec::new());
        for s in seats {
            let i = s.admitted.member();
            if !Arc::ptr_eq(&setup, &s.setup) || s.admitted.epoch() != epoch || s.root() == seal::ABSENT
                || admitted.last().is_some_and(|a: &Admitted| a.member() >= i) {
                return Err(Error::Registration(i));
            }
            roots[i] = s.root();
            trees.push(s.tree);
            admitted.push(s.admitted);
        }
        Ok(Self { setup, epoch, threshold, mode, admitted, trees: OnceLock::from(trees), named: Some(roots) })
    }

    /// The committee of members admitted before, in the roster's order and of one epoch.
    pub fn from_admitted(setup: Arc<Setup>, threshold: usize, mode: Mode, admitted: Vec<Admitted>) -> Result<Self, Error> {
        let epoch = admitted.first().ok_or(Error::Parameters)?.epoch();
        setup.committee_for_batch(epoch.first_slot, 0, &admitted, threshold, mode)?;
        Ok(SlotBlindCommittee { setup, epoch, threshold, mode, admitted, trees: OnceLock::new(), named: None })
    }

    /// The committee with its members' roots as something it trusts names them (a network's manifest, beside the hashes of the registrations):
    /// [`Self::roots`] is these, and nobody hashes a member's tree to check a batch.
    pub fn with_roots(mut self, roots: Vec<Hash>) -> Result<Self, Error> {
        if roots.len() != self.admitted.len() {
            return Err(Error::Parameters);
        }
        self.named = Some(roots);
        Ok(self)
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
        self.named.clone().unwrap_or_else(|| self.trees().iter().map(EpochTree::root).collect())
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
        self.setup.committee_for_window_batch(lane.seq, batch, &self.admitted, self.threshold, self.mode)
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

    /// The part of a locked batch's `orders`, from `threshold` of the members' releases or more: a tape for each order that opens, and for the
    /// others what `policy` says, the keys or a proof of them.
    pub fn key_part(&self, lane: &Lane, anchor: &Digest, pair: u32, orders: &[&SealedOrder], releases: &[Release], policy: ProofPolicy) -> Result<SlotPart, SlotBlindError> {
        let (c, id) = (self.committee(lane, pair as usize)?, batch_id(lane, anchor));
        let keys = c.all_public_keys(&id);
        let full: Vec<FullRelease> = releases.iter().filter_map(|r| with_error(&c, &keys, &id, r)).collect();
        let cts: Vec<&[u8]> = orders.iter().map(|o| &o.ciphertext[..]).collect();
        let block = BlockSpec { epoch: self.epoch, batch_idx: pair as usize, slot: lane.seq, block_id: id, threshold: self.threshold, mode: self.mode };
        // The succinct circuit has a full roster. A partial window uses
        // the already budgeted explicit key set, checked seat by seat.
        let policy = if self.admitted.len() < self.setup.n { ProofPolicy::KeySet } else { policy };
        let (statement, proof) = succinct::open_block_with_u_keys(&self.setup, self.shape()?, &block, self.roots(), &keys, &cts, &full, policy).map_err(SlotBlindError::Part)?;
        let tape = |v: TicketVerdict| if let TicketVerdict::Opened { tape, .. } = v { Some(tape) } else { None };
        Ok(SlotPart { tapes: statement.verdicts.into_iter().map(tape).collect(), proof })
    }

    /// The shape of a proof of this committee's keys, which a verifier takes from nobody.
    fn shape(&self) -> Result<SuccinctShape, SlotBlindError> {
        SuccinctShape::standard_for(&self.setup, self.threshold).map_err(SlotBlindError::Part)
    }

    /// What `part` makes of `orders`, or why it is not their part. Everybody who checks one reads the same, and nobody reads an order as void
    /// that a tape makes again.
    pub fn read(&self, lane: &Lane, anchor: &Digest, pair: u32, orders: &[&SealedOrder], part: &SlotPart) -> Result<Vec<SlotOpening>, SlotBlindError> {
        let (c, id) = (self.committee(lane, pair as usize)?, batch_id(lane, anchor));
        if self.admitted.len() < self.setup.n && matches!(part.proof, VoidProof::Succinct(_)) {
            return Err(Error::Parameters.into());
        }
        if part.tapes.len() != orders.len() {
            return Err(SlotBlindError::Part(SuccinctError::TicketCountMismatch));
        }
        // A void order pays for a key set, and for no more bytes than that.
        if part.proof.wire_len() > self.setup.key_set_len(self.threshold) {
            return Err(SlotBlindError::Long);
        }
        let verdict = |(o, tape): (&&SealedOrder, &Option<Vec<u8>>)| {
            let (ct_digest, mode) = (ct_digest(&o.ciphertext), self.mode);
            tape.clone().map_or(TicketVerdict::Void { ct_digest, mode }, |tape| TicketVerdict::Opened { ct_digest, mode, tape })
        };
        let statement = BlockStatement {
            epoch: self.epoch,
            batch_idx: pair as usize,
            slot: lane.seq,
            block_id: id,
            threshold: self.threshold,
            member_epoch_roots: self.roots(),
            verdicts: orders.iter().zip(&part.tapes).map(verdict).collect(),
        };
        let cts: Vec<&[u8]> = orders.iter().map(|o| &o.ciphertext[..]).collect();
        let opened = succinct::verify_opening_with_u_keys(&self.setup, self.shape()?, &statement, &c.all_public_keys(&id), &cts, &part.proof).map_err(SlotBlindError::Part)?;
        let of = |(o, raw): (&&SealedOrder, Option<Vec<u8>>)| match raw {
            None => SlotOpening::Void,
            Some(r) => r.strip_prefix(&bound(&id, o.ticket, &o.payer)[..]).map_or(SlotOpening::Another, |p| SlotOpening::Order(p.to_vec())),
        };
        Ok(orders.iter().zip(opened).map(of).collect())
    }

    /// Every member's public key for the batch of `lane` over `anchor`, each with its path to the member's root: what a sender needs that
    /// has the roots alone ([`seal::seal`]).
    pub fn columns(&self, lane: &Lane, anchor: &Digest, pair: u32) -> Result<Vec<SilentColumn>, Error> {
        let id = batch_id(lane, anchor);
        self.trees().iter().map(|t| t.open_silent_column(&self.setup, pair as usize, &id)).collect()
    }

    /// The builder's opening of the batch that `lane` locked with `orders`, from the members' releases for its
    /// identity. Nothing for a batch without orders.
    pub fn open(&self, lane: &Lane, anchor: &Digest, batch: usize, orders: &[SlotSealedOrder], releases: &[FullRelease]) -> Result<DirectoryFreeWitness, SlotBlindError> {
        if orders.is_empty() {
            return Ok(DirectoryFreeWitness::Empty);
        }
        if self.admitted.len() < self.setup.n {
            return Err(Error::Parameters.into());
        }
        let cts = listed(orders)?;
        let spec = spec(lane, anchor, self.threshold, self.mode);
        Ok(build_directory_free_witness(&self.setup, self.trees(), &self.admitted, batch, &spec, &cts, releases)?)
    }
}

/// A member's release with `z' = u - Aᵀz` beside it, which a proof of the keys is of. `None` where `r` is not its member's key for the batch.
fn with_error(c: &Committee, keys: &[super::Vector], id: &Hash, r: &Release) -> Option<FullRelease> {
    let (s, z) = (c.setup, c.checked(id, r).ok()?);
    let (q, az) = (s.ring.q, s.ring.apply(&s.matrix, &z, true));
    let centred = |(u, a): (&i32, &i32)| match (u - a).rem_euclid(q) {
        d if d > q / 2 => d - q,
        d => d,
    };
    let z_err = keys[r.member].iter().flatten().zip(az.iter().flatten()).map(centred);
    Some(FullRelease { member: r.member, z_bytes: r.bytes.clone(), z_err_bytes: pack(z_err.map(|v| v + 4), 4) })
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
