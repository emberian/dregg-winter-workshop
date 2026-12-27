// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared account commits to the directory, sealed payment links,
//! the studio collection and credential doors. [`Book::seal`] updates
//! their combined commitment once at the end of a batch. A light reader
//! checks the account opening under the certified batch header.
//!
//! For a compact name, every member reconstructs the owner and locator
//! checks and checks the registered Mosaic rows for the directory action.
//! [`v2`] also checks the compact tables before closing. Legacy uploads,
//! the studio and doors have their own rules. Members replay those too.
//!
//! A standalone [`directory account`](panzk_zkvm::solana_squared::step::closed::directory)
//! has only the directory commitment and can use the paired program key.
//! The shared account here still uses deterministic one-time signatures
//! for the outer commitment. Everybody can compute these keys. The step
//! proof binds the committed value, while committee replay checks how
//! the node obtained it. [`is_names`] reserves this account at admission.
//!
//! **Letters.** On this ledger the payee signs too, so a payer pays an account that a fresh seed opens, and leaves the seed, sealed to the payment address in the payee's
//! record ([`oblivious_naming::mail`]). Envelopes live in certified batch data. Snapshots carry just the count and chain.

use std::collections::VecDeque;
pub mod bound;
pub mod studio_bound;
pub mod v2;

use std::sync::{Arc, Mutex, OnceLock};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_slab::micro_voleith::MicroVoleithProfile;
use dsig_solana_wire::ledger_run::{GENERATION, next_first};
use oblivious_naming::kept;
use oblivious_naming::ledger::{self, DEPTH};
use oblivious_naming::mail::ENVELOPE_BYTES;
use oblivious_naming::forced::Taken;
use oblivious_naming::{ForcedDrainOutcome, MAX_TX_BYTES, NamingError, ObliviousDirectory, SEALED_ENTRY_WIRE_BYTES, SealedDirectoryEntry, ZeroRevealProofBackend, ZeroRevealTx};
use panzk_zkvm::solana_squared::collection::{Book as Studio, CollectionKey, Given, STUDIO as NAME};
use panzk_zkvm::solana_squared::{Account, VkAccount};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, CHOICES, Keys, Ledger, Moves, Root, StepLeg, Transaction, due, narrow, tx_of, wide};
use panzk_zkvm::solana_squared::step::claims::key_of;

use crate::doors::{DoorAct, Doors, DoorsEnv};
use crate::wire::{BinReader, BinWriter};

/// Slots of the ledger that an entry of the forced queue may wait. What L1's queue brings for the directory ([`Book::ordered`]) is done in the batch that takes in its last part.
const WINDOW: u64 = 16;
/// Bytes of a piece without its proof, at most.
const MOST_PIECE: usize = 1 << 13;
/// Names, claims and votes of one batch together, each of which is a proof to check for every member. And letters of one batch: they cost their sender nothing, so they take
/// no room from the others.
pub const MOST: usize = 16;
/// Pieces that one batch mints or moves, and the tree capacity of the persistent studio (`1 << DEPTH`).
pub const MOST_PIECES: usize = 4;
pub const STUDIO: u64 = 1 << panzk_zkvm::solana_squared::collection::DEPTH;
/// The state in which the account waits for its first root.
const FRESH: Root = [u64::from_le_bytes(*b"ssqnames"), 0, 0, 0];
const SALT: u64 = u64::from_le_bytes(*b"ssq-name");
/// The last words but one of a batch's data that has names.
const MARK: u64 = u64::from_le_bytes(*b"ssq-dir2");

/// What makes the account's keys. Everybody has it.
fn seed() -> [u8; 32] {
    short_digest(b"solana-squared.names-key/v1", &[&0u64.to_le_bytes()])
}

/// All directory accounts use the same seed. Keep the two most recent
/// generations so a speculative rollover leaves both sides available.
struct Generation {
    number: u64,
    choices: [OnceLock<Keys>; CHOICES as usize],
    #[cfg(test)]
    built: std::sync::atomic::AtomicUsize,
}

impl Generation {
    // Compute the tree only once per choice, outside the cache mutex.
    fn choice(&self, c: u32) -> &Keys {
        self.choices[c as usize].get_or_init(|| {
            #[cfg(test)]
            self.built.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            Keys::of_generation(seed(), self.number, c)
        })
    }

    fn candidates(&self) -> impl Iterator<Item = &Keys> {
        (0..CHOICES).map(|c| self.choice(c))
    }
}

fn keys(nonce: u64) -> Arc<Generation> {
    static RECENT: Mutex<VecDeque<Arc<Generation>>> = Mutex::new(VecDeque::new());
    let number = nonce / GENERATION;
    let mut recent = RECENT.lock().unwrap_or_else(|e| e.into_inner());
    let found = recent.iter().position(|g| g.number == number).and_then(|i| recent.remove(i));
    let g = found.unwrap_or_else(|| Arc::new(Generation {
        number,
        choices: std::array::from_fn(|_| OnceLock::new()),
        #[cfg(test)]
        built: std::sync::atomic::AtomicUsize::new(0),
    }));
    recent.push_front(g.clone());
    recent.truncate(2);
    g
}

fn short_digest(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

/// The directory's account: the home of its first key.
pub fn account() -> Root {
    key_of(&ledger::ACCOUNT)
}

/// Whether `k` is the directory's account: nobody's action has it.
pub fn is_names(k: &Root) -> bool {
    *k == account()
}

/// The account, as legacy non-bound ledgers begin with it.
pub fn genesis() -> Vec<(Root, Account)> {
    vec![(account(), step::account(&keys(0).choice(0).vk(), &FRESH))]
}

/// The account, as proof-settled (`L1ZkProof`) bound-directory ledgers begin with it:
/// keyed with the 6-shape `boundKey` lane-18 VK and genesis `Frame` commitment.
/// Never uses `names::seed()`.
pub fn bound_genesis(env: &bound::BoundDirectoryEnv) -> Vec<(Root, Account)> {
    vec![env.genesis_account()]
}

/// Whether nothing kept has changed yet, so that the account has no root.
pub fn untouched(l: &Ledger) -> bool {
    held(l).is_none_or(|v| v.commitment == wide(&FRESH))
}

fn held(l: &Ledger) -> Option<&VkAccount> {
    l.get(&account())?.as_vk()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Letter {
    pub number: u64,
    pub envelope: Vec<u8>,
}

/// The tiers of a name's proof that a network of this profile takes: none that is weaker than what the network says of its other proofs. Whoever registers names the tier in the proof.
fn accepted(profile: BinZkProfile) -> &'static [ZeroRevealProofBackend] {
    use ZeroRevealProofBackend::{MicroVoleith, UniformPlan};
    // The other two tiers of `MicroVoleith` are for classical adversaries.
    static FULL: [ZeroRevealProofBackend; 3] = [MicroVoleith(MicroVoleithProfile::Qrom128), UniformPlan(BinZkProfile::Standard128), UniformPlan(BinZkProfile::Everyday80)];
    match profile {
        BinZkProfile::Everyday80 => &FULL,
        _ => &FULL[..2],
    }
}

/// The directory and the authenticated mail cursor between batches.
#[derive(Clone)]
pub struct Names {
    pub(crate) v2: Arc<v2::State>,
    pub dir: Arc<ObliviousDirectory>,
    sent: u64,
    /// The chain of all letters so far.
    mail: [u8; 32],
}

impl Names {
    pub fn scope(inst: &Root) -> [u8; 32] {
        ledger::scope(wide(inst)[..32].try_into().expect("32 bytes"))
    }

    pub fn new(inst: &Root) -> Result<Self, String> {
        let dir = ObliviousDirectory::new(Self::scope(inst), DEPTH, WINDOW).map_err(|e| format!("{e:?}"))?;
        Ok(Names { v2: Arc::default(), dir: Arc::new(dir), sent: 0, mail: [0; 32] })
    }

    pub fn new_for(inst: &Root, bound_env: Option<&bound::BoundDirectoryEnv>) -> Result<Self, String> {
        let mut names = Self::new(inst)?;
        if let Some(b) = bound_env {
            let mut v2 = (*names.v2).clone();
            v2.machine = b.genesis_directory();
            names.v2 = Arc::new(v2);
        }
        Ok(names)
    }

    /// The names' part of the account's state: of the directory's root digest, the letters' chain and their number.
    pub fn digest(&self) -> [u8; 32] {
        ledger::names(&self.dir.directory_root(), &self.mail().0, self.sent)
    }

    /// The letters' chain and number, which open [`Self::commitment`] beside the root.
    pub fn mail(&self) -> ([u8; 32], u64) {
        (self.v2.mail(&self.dir.directory_scope(), &self.mail), self.sent)
    }

    pub fn v2_metadata(&self, whole: bool) -> Result<serde_json::Value, String> {
        self.v2.metadata(&self.dir.directory_scope(), &self.mail, whole)
    }

    fn post(&mut self, envelope: &[u8]) -> Result<Letter, String> {
        let next = self.sent.checked_add(1).ok_or("letter counter exhausted")?;
        let letter = Letter { number: self.sent, envelope: envelope.to_vec() };
        self.mail = ledger::letter_after(&self.mail, envelope);
        self.sent = next;
        Ok(letter)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.bytes(&self.dir.to_bytes().expect("a directory of handles alone"));
        w.u64(self.sent);
        w.fixed(&self.mail);
        w.u32(0);
        self.v2.write(&mut w);
        w.finish()
    }

    pub fn from_bytes(inst: &Root, b: &[u8]) -> Option<Self> {
        Self::from_bytes_for(inst, b, None)
    }

    pub fn from_bytes_for(inst: &Root, b: &[u8], bound_env: Option<&bound::BoundDirectoryEnv>) -> Option<Self> {
        let mut r = BinReader::new(b);
        let dir = ObliviousDirectory::from_bytes(r.slice(b.len())?).filter(|d| d.directory_scope() == Self::scope(inst) && d.depth() == DEPTH)?;
        let (sent, mail) = (r.u64()?, r.fixed()?);
        // The envelopes are in the archive of batches, and none is here.
        if r.u32()? != 0 { return None; }
        // R3: begin replay from bound_env.genesis_directory() so any pre-Configure seal
        // replays on the exact bound genesis key/epoch and preserves batch_seq + bound_v2_chain.
        let v2 = v2::State::read_for(
            &Self::scope(inst),
            &mut r,
            bound_env.map(bound::BoundDirectoryEnv::genesis_directory),
        )?;
        r.is_empty().then_some(Names { v2: Arc::new(v2), dir: Arc::new(dir), sent, mail })
    }

}

/// A sparse, rebuildable index into the certified batch archive. Only the
/// reader owns this. Neither drafts nor snapshots copy envelopes or offsets.
#[derive(Default)]
pub(crate) struct LetterIndex {
    // Half-open range of batches indexed, with their first and next letter.
    range: Option<((u64, u64), (u64, u64))>,
    batches: std::collections::BTreeMap<u64, u64>,
}

impl LetterIndex {
    pub(crate) fn page(&mut self, seq: u64, sent: u64, from: u64,
        mut read: impl FnMut(u64) -> Result<Vec<Vec<u8>>, String>) -> Result<Vec<Letter>, String> {
        if from >= sent { return Ok(vec![]); }
        // Walk back only to the requested cursor. A reader starting from
        // a checkpoint can serve recent mail without the genesis archive.
        let tip = (seq, sent);
        let (mut low, high) = self.range.unwrap_or((tip, tip));
        let gap = "letter history disagrees with the certified cursor";
        if seq < high.0 || sent < high.1 || from >= high.1 {
            self.batches.clear();
            self.range = None;
            low = tip;
        } else if sent > high.1 {
            let mut next = tip;
            while next.1 > high.1 {
                let at = next.0.checked_sub(1).filter(|&i| i >= high.0).ok_or(gap)?;
                let first = next.1.checked_sub(read(at)?.len() as u64).filter(|&n| n >= high.1).ok_or(gap)?;
                if first < next.1 { self.batches.insert(first, at); }
                next = (at, first);
            }
        }
        while low.1 > from {
            let at = low.0.checked_sub(1).ok_or(gap)?;
            let first = low.1.checked_sub(read(at)?.len() as u64).ok_or(gap)?;
            if first < low.1 { self.batches.insert(first, at); }
            low = (at, first);
        }
        self.range = Some((low, tip));
        let start = *self.batches.range(..=from).next_back().ok_or(gap)?.0;
        let end = sent.min(from.saturating_add(64));
        let mut page = Vec::new();
        for (&first, &at) in self.batches.range(start..end) {
            for (i, envelope) in read(at)?.into_iter().enumerate() {
                let number = first.checked_add(i as u64).ok_or(gap)?;
                if (from..end).contains(&number) {
                    if number != from + page.len() as u64 { return Err(gap.into()); }
                    page.push(Letter { number, envelope });
                }
            }
        }
        if page.len() as u64 != end - from { return Err(gap.into()); }
        Ok(page)
    }
}

/// The studio of a ledger where nobody has minted.
pub fn studio() -> Studio {
    Studio::new(CollectionKey::new(NAME))
}

/// What the proofs of the studio's pieces are bound to on the ledger of `inst`.
pub fn studio_of(inst: &Root) -> [u8; 50] {
    kept::studio(wide(inst)[..32].try_into().expect("32 bytes"))
}

/// What the account's state is. `doors` is [`crate::doors::Doors::digest`].
pub fn commitment(names: &Names, studio: &Studio, doors: &[u8; 32]) -> Root {
    commitment_of(&names.digest(), studio, doors)
}

fn commitment_of(digest: &[u8; 32], studio: &Studio, doors: &[u8; 32]) -> Root {
    key_of(&ledger::state(digest, &studio.state().commitment(), doors))
}

/// Whether the ledger's account has the state of these; on a bound-key (`L1ZkProof`) network
/// compares against `Frame::commitment()` under `boundKey`. On legacy non-bound networks compares
/// against `names::commitment(...)`.
pub fn held_by(
    names: &Names,
    of: &Studio,
    doors: &[u8; 32],
    closed: &[u8; 32],
    inst: &Root,
    l: &Ledger,
    bound_env: Option<&bound::BoundDirectoryEnv>,
) -> bool {
    if let Some(b) = bound_env {
        // Studio changes authenticate the current directory frame, including its
        // metadata. Legacy mail and unproved doors remain at genesis.
        return names.sent == 0
            && names.mail == [0; 32]
            && doors == closed
            && held(l).is_some_and(|v| {
                v.vk == wide(&b.key.bound_vk())
                    && v.commitment == wide(&b.frame(names, of).commitment())
            });
    }
    let at = held(l).map(|v| v.commitment).filter(|c| *c != wide(&FRESH));
    at.unwrap_or_else(|| Names::new(inst).map_or([0; 50], |n| wide(&commitment(&n, &studio(), closed)))) == wide(&commitment(names, of, doors))
}

/// What came of something that L1 ordered for the directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Outcome {
    /// The name is registered or changed.
    Done = 0,
    /// It did not become whole in its time.
    Unfinished = 1,
    /// It is no transaction of a name.
    Malformed = 2,
    /// Its proof is no good, or is of a tier that this network does not take.
    Proof = 3,
    Taken = 4,
    /// Who asks for the change is not the owner, or there is no such name.
    NotTheOwners = 5,
    /// It replaces another record than the name has.
    Stale = 6,
    FeeSpent = 7,
    /// Anything else that the directory refuses.
    Refused = 8,
}

impl Outcome {
    const ALL: [Outcome; 9] = {
        use Outcome::*;
        [Done, Unfinished, Malformed, Proof, Taken, NotTheOwners, Stale, FeeSpent, Refused]
    };

    fn of(e: &NamingError) -> Self {
        use NamingError::*;
        match e {
            NameAlreadyRegistered => Outcome::Taken,
            OwnerAuthMismatch | NameNotRegistered => Outcome::NotTheOwners,
            ExpectedRecordSeqMismatch { .. } => Outcome::Stale,
            FeeNullifierAlreadySpent => Outcome::FeeSpent,
            ProofVerificationFailed(_) | CircuitWitness(_) | MicroVoleith(_) => Outcome::Proof,
            _ => Outcome::Refused,
        }
    }
}

/// What a batch does to what is kept.
#[derive(Clone, Default)]
pub struct Book {
    v2_ops: Vec<Vec<u8>>,
    /// In execution order, carried into both trial and final seals.
    payouts: Vec<Root>,
    v2_expiry: bool,
    /// Bound-key lane-18 `DirectoryEdit` claims already appended to the batch and VM-verified,
    /// awaiting ZK proving during `Book::seal`.
    pub(crate) pending_bound: Vec<bound::PendingBoundEdit>,
    pub(crate) pending_studio: Vec<studio_bound::PendingStudio>,
    /// What came of what L1 ordered, by what each upload goes by ([`oblivious_naming::forced::upload`]).
    ordered: Vec<([u8; 32], Outcome)>,
    entries: Vec<SealedDirectoryEntry>,
    letters: Vec<Letter>,
    /// The directory is another than before, if only by what waited and was refused.
    moved: bool,
    /// The pieces minted and moved, without their proofs.
    pieces: Vec<Vec<u8>>,
    /// Every entry is published in execution order. Some update only
    /// the separate bound account and need no directory seal.
    doors: Vec<crate::doors::Entry>,
    publish_only: usize,
    acts: usize,
}

impl Book {
    pub fn is_empty(&self) -> bool {
        !self.v2_expiry && self.v2_ops.is_empty() && self.pending_bound.is_empty() && !self.moved && self.letters.is_empty() && self.pieces.is_empty() && self.doors.len() == self.publish_only
    }

    pub fn has_published(&self) -> bool {
        !self.is_empty() || !self.doors.is_empty()
    }

    fn room(&self) -> Result<(), String> {
        if self.entries.len() + self.acts < MOST { Ok(()) } else { Err("this batch has all the names, claims and votes it can: send it for the next".into()) }
    }

    /// Register or change a name.
    pub fn name(&mut self, names: &mut Arc<Names>, tx: &[u8], profile: BinZkProfile) -> Result<(), String> {
        self.room()?;
        if tx.len() > MAX_TX_BYTES {
            return Err("a name's transaction is not that long".into());
        }
        let tx = ZeroRevealTx::from_bytes(tx).ok_or("not a name's transaction")?;
        let refused = |e| format!("the directory refuses it: {e:?}");
        let checked = names.dir.validate_tx(&tx, accepted(profile)).map_err(refused)?;
        let dir = Arc::make_mut(&mut Arc::make_mut(names).dir);
        let slot = dir.apply_checked(checked).map_err(refused)?;
        self.entries.push(dir.entry_at_slot(slot).expect("the entry it just made").clone());
        self.moved = true;
        Ok(())
    }

    pub fn letter(&mut self, names: &mut Arc<Names>, envelope: &[u8]) -> Result<u64, String> {
        if self.letters.len() == MOST {
            return Err("this batch has all the letters it can: send it for the next".into());
        }
        if envelope.len() != ENVELOPE_BYTES {
            return Err("not a sealed link".into());
        }
        let l = Arc::make_mut(names).post(envelope)?;
        self.letters.push(l);
        Ok(self.letters.last().expect("it was pushed").number)
    }

    /// Do what somebody asks for at a door: what they are told.
    pub fn door(&mut self, doors: &mut Arc<Doors>, env: &DoorsEnv, a: &DoorAct) -> Result<serde_json::Value, String> {
        self.room()?;
        let mut next = Doors::clone(doors);
        let (e, told) = next.act(env, a)?;
        *doors = Arc::new(next);
        self.doors.push(e);
        self.acts += 1;
        Ok(told)
    }

    /// Record an already-validated door entry that also updates `names::account()` (e.g. gated-pool `bad` deposits).
    pub(crate) fn push_door_entry(&mut self, e: crate::doors::Entry) -> Result<(), String> {
        self.room()?;
        self.doors.push(e);
        self.acts += 1;
        Ok(())
    }

    /// Record a bound L1-proved credential door entry for publication in `tape.far`
    /// without mutating `names::account()` (so bound `directoryV2` coexists cleanly).
    pub(crate) fn push_bound_door_entry(&mut self, e: crate::doors::Entry) -> Result<(), String> {
        self.room()?;
        self.doors.push(e);
        self.publish_only += 1;
        self.acts += 1;
        Ok(())
    }

    /// Notes came to the shielded account at the places from `from` on.
    pub fn notes(&mut self, doors: &mut Arc<Doors>, env: &DoorsEnv, from: u64, made: &[[u8; 32]], clean: bool) {
        if env.pool.is_some() {
            self.doors.extend(Arc::make_mut(doors).notes(env, from, made, clean));
        }
    }

    /// Mint a piece or move one ([`Given::to_bytes`]): its number.
    pub fn piece(&mut self, studio: &mut Arc<Studio>, inst: &Root, given: &[u8], profile: BinZkProfile) -> Result<u64, String> {
        if self.pieces.len() == MOST_PIECES {
            return Err("this batch has all the pieces it can: no room left for it in this one, send it for the next".into());
        }
        let given = Given::from_bytes(given).ok_or("not a piece")?;
        let (body, count) = (given.body(), studio.state().count);
        let number = match &given {
            Given::New(_) if count == STUDIO => return Err("the studio is full".into()),
            Given::New(_) => count,
            Given::On(h) => h.number,
        };
        let leg = studio.place(given)?;
        Arc::make_mut(studio).take(&studio_of(inst), &[0; 50], &leg, profile)?;
        self.pieces.push(body);
        Ok(number)
    }

    pub(crate) fn record_studio(&mut self, body: Vec<u8>, pending: studio_bound::PendingStudio) {
        self.pieces.push(body);
        self.pending_studio.push(pending);
    }

    /// Take in the entry at `place` of L1's queue, which is for the directory, in the ledger's slot `slot`. Where it makes an upload whole, the name is registered here, before any action of
    /// the batch: whoever makes the batch cannot fill it with other names first, and [`Self::room`] is not asked.
    pub fn ordered(
        &mut self,
        names: &mut Arc<Names>,
        payload: &[u8],
        place: u64,
        slot: u64,
        profile: BinZkProfile,
        deposit: (Root, u64),
        bound_mode: bool,
    ) {
        let paid = names.v2.setup.as_ref().and_then(|s| s.lease.as_ref())
            .is_some_and(|fee| deposit == (key_of(&fee.treasury), fee.lamports));
        let dir = Arc::make_mut(&mut Arc::make_mut(names).dir);
        match dir.take_inbox(payload, place, slot, paid) {
            Taken::Nothing => return,
            Taken::Compact(id, payload, lease) => {
                // R1: on a bound-key L1ZkProof network, forced L1 uploads cannot step
                // `names.v2.machine` without a lane-18 bound claim (and paid L1 deposits are
                // not L2 `leasePaidTx` legs). Refuse BEFORE touching `names.v2.machine`!
                if bound_mode {
                    self.ordered.push((id, Outcome::Refused));
                } else {
                    let came = if lease { v2::Came::Paid } else { v2::Came::L1 };
                    let before = names.v2.machine.receipts().len();
                    let what = match self.v2(names, &[0; 32], slot, &payload, Some(came)) {
                        Ok(_) if names.v2.machine.receipts().len() == before => Outcome::Done,
                        _ => Outcome::Refused,
                    };
                    self.ordered.push((id, what));
                }
            }
            Taken::Kept => {}
            Taken::Bad(id) => self.ordered.push((id, Outcome::Malformed)),
            Taken::Queued(id) => {
                if bound_mode {
                    // R1/S2: refuse legacy v1 forced inbox uploads on bound-key networks without
                    // mutating the legacy v1 directory.
                    self.ordered.push((id, Outcome::Refused));
                } else {
                    for o in dir.drain_all_forced(accepted(profile)) {
                        let what = match o {
                            ForcedDrainOutcome::Included { slot_idx, .. } => {
                                self.entries.extend(dir.entry_at_slot(slot_idx).cloned());
                                Outcome::Done
                            }
                            ForcedDrainOutcome::Rejected { reason, .. } => Outcome::of(&reason),
                        };
                        self.ordered.push((id, what));
                    }
                }
            }
        }
        self.moved = true;
    }

    /// Drop the uploads that are not whole and for which the next entry of L1's queue, the one at `place`, is too late.
    pub fn unfinished(&mut self, names: &mut Arc<Names>, place: u64) {
        if names.dir.uploads_over(place) {
            let over = Arc::make_mut(&mut Arc::make_mut(names).dir).drop_uploads(place);
            self.ordered.extend(over.into_iter().map(|id| (id, Outcome::Unfinished)));
            self.moved = true;
        }
    }

    /// Close the directory's epoch where a name changed, and leave its root in the ledger.
    /// On a bound-key (`L1ZkProof`) network, proves all queued `DirectoryEdit` claims + closing
    /// `DirectorySeal` under `ClosingBook` lane 18 (`Proof::Proven`) and NEVER calls `names::seed()`.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_with_bound(
        &self,
        names: &mut Arc<Names>,
        studio: &Studio,
        doors: &[u8; 32],
        batch: &mut Batch,
        proofs: &mut Vec<Option<panzk_zkvm::solana_squared::evidence::Proof>>,
        recursive: &mut bool,
        bound_env: Option<&bound::BoundDirectoryEnv>,
        seq: u64,
        prove: bool,
        entropy: [u8; 32],
    ) -> Result<(), String> {
        if self.is_empty() {
            return Ok(());
        }
        if let Some(b) = bound_env {
            if self.pending_studio.len() != self.pieces.len() {
                return Err("Studio transition without a bound proof".into());
            }
            if !self.pending_studio.is_empty() {
                if prove {
                    for (idx, pending) in self.pending_studio.iter().enumerate() {
                        let claim = batch.claims().get(pending.claim_idx).ok_or("missing Studio claim")?;
                        let proof = studio_bound::prove_studio(
                            b, batch.instance(), claim, pending, seq, idx, entropy,
                        )?;
                        let at = proofs.get_mut(pending.claim_idx).ok_or("missing Studio proof slot")?;
                        *at = Some(proof);
                    }
                }
                *recursive = true;
                // A Studio-only batch preserves the entire directory frame.
                if !self.v2_expiry && self.v2_ops.is_empty() && self.pending_bound.is_empty()
                    && !self.moved && self.letters.is_empty() && self.doors.len() == self.publish_only
                {
                    return Ok(());
                }
            }
            let slot = batch.ledger().slot;
            let inst = *batch.instance();
            if prove {
                for (idx, pending) in self.pending_bound.iter().enumerate() {
                    let claim = batch
                        .claims()
                        .get(pending.claim_idx)
                        .ok_or("missing pending bound directory claim")?
                        .clone();
                    let proof = bound::prove_pending_edit(b, &inst, &claim, pending, seq, idx, entropy)?;
                    let slot_ref = proofs
                        .get_mut(pending.claim_idx)
                        .ok_or("missing proof slot for bound directory edit")?;
                    *slot_ref = Some(proof);
                }
            }
            let seal_idx = self.pending_bound.len();
            let before_dir = names.v2.machine.clone();
            let seal_meta = names.v2.bound_meta();
            // Advance `names.v2` in lockstep via `SealBatch(slot)` (without emitting an
            // extra `AdvanceClock` `DirectoryEdit`; B1 lets `SealBatch` advance `machine.slot()`
            // while keeping `DirectoryMeta` unchanged across the seal).
            // R1/R3: ensures a bound batch with `self.moved` (e.g., refused inbox upload before
            // Op::Configure) also closes `names.v2` so `batch_seq`, `bound_v2_chain`, and
            // `bound_meta_slot` stay aligned on restart!
            let next_v2 = names.v2.closed_bound(&names.dir.directory_scope(), slot)?;
            Arc::make_mut(names).v2 = next_v2;
            bound::append_directory_seal(
                b,
                &before_dir,
                &seal_meta,
                studio,
                batch,
                proofs,
                seq,
                slot,
                prove,
                entropy,
                seal_idx,
            )?;
            *recursive = true;
            return Ok(());
        }
        self.seal(names, studio, doors, batch, seq)
    }

    /// Close the directory's epoch where a name changed, and leave its root in the ledger. The batch is number `seq`, in the ledger's slot.
    pub fn seal(&self, names: &mut Arc<Names>, studio: &Studio, doors: &[u8; 32], batch: &mut Batch, seq: u64) -> Result<(), String> {
        if self.is_empty() {
            return Ok(());
        }
        self.close_v2(names, batch.ledger().slot)?;
        let root = if self.moved {
            let dir = Arc::make_mut(&mut Arc::make_mut(names).dir);
            dir.finalize_epoch(batch.ledger().slot).map_err(|e| format!("the directory: {e:?}"))?
        } else {
            names.dir.directory_root()
        };
        self.seal_root(names, &root, studio, doors, batch, seq)
    }

    /// Apply the same ledger steps to a trial batch without copying or advancing the directory.
    pub(crate) fn preview_seal(
        &self,
        names: &Names,
        studio: &Studio,
        doors: &[u8; 32],
        batch: &mut Batch,
        bound_env: Option<&bound::BoundDirectoryEnv>,
        seq: u64,
    ) -> Result<(), String> {
        if self.is_empty() {
            return Ok(());
        }
        if let Some(b) = bound_env {
            let mut trial = Arc::new(names.clone());
            let mut dummy_proofs = vec![None; batch.claims().len()];
            let mut dummy_recursive = false;
            return self.seal_with_bound(
                &mut trial,
                studio,
                doors,
                batch,
                &mut dummy_proofs,
                &mut dummy_recursive,
                Some(b),
                seq,
                false,
                [0; 32],
            );
        }
        let mut trial;
        let names = if self.v2_expiry || !self.v2_ops.is_empty() {
            trial = Arc::new(names.clone());
            self.close_v2(&mut trial, batch.ledger().slot)?;
            trial.as_ref()
        } else { names };
        let root = if self.moved {
            names.dir.preview_epoch(batch.ledger().slot).map_err(|e| format!("the directory: {e:?}"))?
        } else {
            names.dir.directory_root()
        };
        self.seal_root(names, &root, studio, doors, batch, seq)
    }

    fn seal_root(&self, names: &Names, root: &oblivious_naming::DirectoryRoot, studio: &Studio, doors: &[u8; 32], batch: &mut Batch, seq: u64) -> Result<(), String> {
        let digest = ledger::names(root, &names.mail().0, names.sent);
        let state = commitment_of(&digest, studio, doors);
        let key = account();
        let v = held(batch.ledger()).ok_or("this ledger does not begin with the directory's account")?;
        let nonce = v.nonce;
        let vk = narrow(&v.vk).ok_or("the directory's key")?;
        let salt = if self.payouts.is_empty() {
            [seq, SALT, 0, 0]
        } else {
            // The shield verifier fixes the payment salt to the note and
            // box nonce. Bind those transactions into the directory side.
            step::chain(&[[seq, SALT, nonce, batch.ledger().slot], *batch.instance(),
                key, narrow(&v.commitment).ok_or("directory commitment")?, state, step::chain(&self.payouts)])
        };
        let current = keys(nonce);
        let now = current.candidates().find(|k| k.vk() == vk).ok_or("the directory's account is not under a key of its own")?;
        if !due(nonce) {
            return step(batch, key, state, salt, now);
        }

        let no_place = "no next key of the directory's account has a place";
        let generation = keys(next_first(nonce).ok_or(no_place)?);
        let next = generation.candidates().find(|k| batch.may_change(&key, &k.vk(), nonce)).ok_or(no_place)?;
        let by = now.changes(&key, &next.vk(), nonce, batch.instance()).ok_or("the directory's account has no change of key left")?;
        batch.change_key(key, next.vk(), by).map_err(|e| format!("{e:?}"))?;
        step(batch, key, state, salt, next)
    }

    /// What of this goes into the batch's data: blocks of four words, of which the last ends in a mark and the number of words before the two.
    pub fn published(&self) -> Vec<Root> {
        if !self.has_published() {
            return vec![];
        }
        let mut w = BinWriter::new();
        w.u32(self.entries.len() as u32);
        self.entries.iter().for_each(|e| w.fixed::<SEALED_ENTRY_WIRE_BYTES>(e.to_bytes()[..].try_into().expect("an entry")));
        w.u32(self.letters.len() as u32);
        self.letters.iter().for_each(|l| w.fixed::<ENVELOPE_BYTES>(l.envelope[..].try_into().expect("an envelope")));
        w.u32(self.pieces.len() as u32);
        self.pieces.iter().for_each(|p| w.bytes(p));
        w.u32(self.doors.len() as u32);
        self.doors.iter().for_each(|e| w.bytes(&e.to_bytes()));
        w.u32(self.ordered.len() as u32);
        for (id, what) in &self.ordered {
            w.fixed(id);
            w.u8(*what as u8);
        }
        if !self.v2_ops.is_empty() {
            w.fixed(v2::MAGIC);
            w.u32(self.v2_ops.len() as u32);
            self.v2_ops.iter().for_each(|b| w.bytes(b));
        }
        let mut b = w.finish();
        b.resize((b.len() + 16).next_multiple_of(32) - 16, 0);
        let words = b.len() as u64 / 8;
        b.extend(MARK.to_le_bytes());
        b.extend(words.to_le_bytes());
        let words: Vec<u64> = b.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
        words.as_chunks::<4>().0.to_vec()
    }
}

/// Move the directory's account to `state`. It has no lamports and pays no fee.
fn step(batch: &mut Batch, key: Root, state: Root, salt: Root, signer: &Keys) -> Result<(), String> {
    let moves = Moves::lamports(0);
    let tx = tx_of(&salt, &[], std::iter::once(key));
    let digest = batch.leg_digest(&tx, &key, &state, &moves).ok_or("the directory's account")?;
    let v = held(batch.ledger()).ok_or("the directory's account")?;
    if wide(&signer.vk()) != v.vk {
        return Err("the directory's account is not under a key of its own".into());
    }
    let auth = Auth::Signed(signer.sign(v.nonce, &digest).ok_or("the directory's account has a change of key overdue")?);
    batch.transaction(&Transaction { salt, legs: vec![StepLeg { key, commitment: state, moves, auth }], ..Transaction::default() }).map_err(|e| format!("{e:?}"))
}

/// What a batch published of what it changed.
#[derive(Debug, Default)]
pub struct Published {
    pub v2_ops: Vec<Vec<u8>>,
    pub entries: Vec<SealedDirectoryEntry>,
    pub letters: Vec<Vec<u8>>,
    /// [`Given::body`] of each piece minted or moved.
    pub pieces: Vec<Vec<u8>>,
    /// What changed at the doors, in order.
    pub doors: Vec<crate::doors::Entry>,
    /// What came of what L1 ordered, by what each upload goes by.
    pub ordered: Vec<([u8; 32], Outcome)>,
}

/// It, from the data after a batch's tape, where `accounts` words of accounts follow it. `None` where there is some that does not read.
pub fn published_in(data: &[u8], accounts: usize) -> Option<Published> {
    let data = data.get(..data.len().checked_sub(accounts.checked_mul(8)?)?)?;
    let (rest, count) = data.split_last_chunk::<8>()?;
    let (rest, mark) = rest.split_last_chunk::<8>()?;
    if u64::from_le_bytes(*mark) != MARK {
        return Some(Published::default());
    }
    let from = rest.len().checked_sub(usize::try_from(u64::from_le_bytes(*count)).ok()?.checked_mul(8)?)?;
    let mut r = BinReader::new(&rest[from..]);
    let entries = (0..r.u32()?).map(|_| SealedDirectoryEntry::from_bytes(&r.fixed::<SEALED_ENTRY_WIRE_BYTES>()?).ok()).collect::<Option<_>>()?;
    let letters = (0..r.u32()?).map(|_| Some(r.fixed::<ENVELOPE_BYTES>()?.to_vec())).collect::<Option<_>>()?;
    let pieces = (0..r.u32()?).map(|_| r.vec(MOST_PIECE)).collect::<Option<_>>()?;
    let doors = (0..r.u32()?).map(|_| crate::doors::Entry::from_bytes(r.slice(crate::doors::MOST_ENTRY)?)).collect::<Option<_>>()?;
    let ordered = (0..r.u32()?).map(|_| Some((r.fixed()?, *Outcome::ALL.get(usize::from(r.u8()?))?))).collect::<Option<_>>()?;
    let v2_ops = if r.0.starts_with(v2::MAGIC) {
        r.fixed::<8>()?;
        (0..r.u32()?).map(|_| r.vec(MAX_TX_BYTES)).collect::<Option<_>>()?
    } else { vec![] };
    Some(Published { entries, letters, pieces, doors, ordered, v2_ops })
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::step::home_of;

    #[test]
    fn the_account_is_the_home_of_its_first_key() {
        assert_eq!(home_of(&Keys::new(seed()).vk(), None, &FRESH, 0), account());
    }

    /// The directory's account goes on when its keys are due: it is where it was, and each batch moves its state.
    #[test]
    fn the_directory_outlives_its_keys() {
        let (first, inst) = (Keys::new(seed()), [7; 4]);
        let v = VkAccount { vk: wide(&first.vk()), floor: None, commitment: wide(&FRESH), port: vec![], nonce: 767 };
        let mut l = Ledger::genesis(vec![(account(), Account::Vk(v))], &[]).unwrap();
        let (mut names, studio) = (Arc::new(Names::new(&inst).unwrap()), studio());
        let (book, doors) = (Book { moved: true, ..Book::default() }, [0; 32]);
        let next = keys(GENERATION);
        for (seq, nonce) in [(1, 768), (2, 1_025), (3, 1_026)] {
            let mut b = Batch::new(inst, &l);
            b.tick();
            let mut preview = b.clone();
            book.preview_seal(&names, &studio, &doors, &mut preview, None, seq).unwrap();
            book.seal(&mut names, &studio, &doors, &mut b, seq).unwrap();
            assert_eq!(preview.proving_tape(), b.proving_tape());
            b.proving_tape().run().unwrap();
            assert!(b.claims().is_empty());
            l = b.ledger().clone();
            assert_eq!(held(&l).unwrap().nonce, nonce);
            assert!(held_by(&names, &studio, &doors, &doors, &inst, &l, None));
        }
        assert_ne!(held(&l).unwrap().vk, wide(&first.vk()));
        assert_eq!(held(&l).unwrap().vk, wide(&next.choices[0].get().unwrap().vk()));
        assert_eq!(next.built.load(std::sync::atomic::Ordering::Relaxed), 1);
    }

    #[test]
    fn refused_proofs_letters_and_preview_seals_share_the_directory() {
        use dsig_realcrypto::mlkem_diversified::Wallet;
        use oblivious_naming::job::Job;

        let inst = [7; 4];
        let mut names = Arc::new(Names::new(&inst).unwrap());
        let genesis_names = names.clone();
        let wallet = Wallet::from_seed(&[1; 32], &[1; 32]);
        let job = Job {
            secret: [1; 32], random: [65; 32], scope: Names::scope(&inst), guardians: [0; 32],
            replaces: None, account: [1; 32], solana: [1; 32], payment: wallet.address(&wallet.index(&[0; 8])).0, name: "alice".into(),
        };
        let mut tx = ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Qrom128)).unwrap();
        let mut register = Book::default();
        tx.statement.name_key[1] ^= 1;
        assert!(register.name(&mut names, &tx.to_bytes(), BinZkProfile::Everyday80).is_err());
        assert!(Arc::ptr_eq(&names, &genesis_names));
        tx.statement.name_key[1] ^= 1;
        register.name(&mut names, &tx.to_bytes(), BinZkProfile::Everyday80).unwrap();
        assert_eq!(genesis_names.dir.registered_count(), 0);
        assert_eq!(names.dir.registered_count(), 1);

        let mut b = Batch::new(inst, &Ledger::genesis(genesis(), &[]).unwrap());
        let studio = studio();
        b.tick();
        let before = names.dir.directory_root();
        let mut preview = b.clone();
        register.preview_seal(&names, &studio, &[0; 32], &mut preview, None, 0).unwrap();
        assert_eq!(names.dir.directory_root(), before);
        register.seal(&mut names, &studio, &[0; 32], &mut b, 0).unwrap();
        assert_eq!(preview.proving_tape(), b.proving_tape());
        let original = names.clone();
        let mut letters = Book::default();
        for i in 0..MOST {
            let old = names.clone();
            letters.letter(&mut names, &[i as u8; ENVELOPE_BYTES]).unwrap();
            assert!(Arc::ptr_eq(&names.dir, &old.dir));
            let mut preview = names.clone();
            let mut batch = Batch::new(inst, b.ledger());
            batch.tick();
            let mut trial = batch.clone();
            letters.preview_seal(&names, &studio, &[0; 32], &mut trial, None, 1).unwrap();
            letters.seal(&mut preview, &studio, &[0; 32], &mut batch, 1).unwrap();
            assert_eq!(trial.proving_tape(), batch.proving_tape());
            assert!(Arc::ptr_eq(&preview, &names));
            assert!(Arc::ptr_eq(&preview.dir, &original.dir));
        }
        assert_eq!(original.mail().1, 0);
        assert_eq!(names.mail().1, MOST as u64);
        assert_eq!(Names::from_bytes(&inst, &names.to_bytes()).unwrap().digest(), names.digest());
    }

    /// What L1 ordered is registered in a batch that has all the names it can, and what came of it is in the batch's data whether it is good or not.
    #[test]
    fn a_name_that_l1_ordered_needs_no_room_and_is_answered_for() {
        use dsig_realcrypto::mlkem_diversified::Wallet;
        use oblivious_naming::forced::{UPLOAD_ENTRIES, upload};
        use oblivious_naming::job::Job;

        let inst = [7; 4];
        let wallet = Wallet::from_seed(&[1; 32], &[1; 32]);
        let tx = |secret: u8, name: &str| {
            let job = Job {
                secret: [secret; 32], random: [secret ^ 64; 32], scope: Names::scope(&inst), guardians: [0; 32],
                replaces: None, account: [1; 32], solana: [1; 32], payment: wallet.address(&wallet.index(&[0; 8])).0, name: name.into(),
            };
            ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128)).unwrap()
        };
        let mut names = Arc::new(Names::new(&inst).unwrap());
        let mut book = Book { acts: MOST, ..Book::default() };
        let take = |book: &mut Book, names: &mut Arc<Names>, entries: &[Vec<u8>]| entries.iter().for_each(|e| book.ordered(names, e, 5, 5, BinZkProfile::Standard128, ([0; 4], 0), false));
        let alice = tx(1, "alice");
        assert!(book.name(&mut names, &alice.to_bytes(), BinZkProfile::Standard128).unwrap_err().contains("all the names"));
        let (first, entries) = upload(&alice.to_bytes()).unwrap();
        take(&mut book, &mut names, &entries);
        let (again, entries) = upload(&tx(2, "alice").to_bytes()).unwrap();
        take(&mut book, &mut names, &entries);
        let mut bad = tx(3, "bob");
        bad.statement.name_key[1] ^= 1;
        let (bad, entries) = upload(&bad.to_bytes()).unwrap();
        take(&mut book, &mut names, &entries);
        let (never, entries) = upload(&tx(4, "carol").to_bytes()).unwrap();
        take(&mut book, &mut names, &entries[..2]);
        assert_eq!((names.dir.registered_count(), names.dir.forced_box_len(), names.dir.uploads()), (1, 0, 1));
        book.unfinished(&mut names, 5 + UPLOAD_ENTRIES);
        assert_eq!(names.dir.uploads(), 1);
        book.unfinished(&mut names, 6 + UPLOAD_ENTRIES);
        assert_eq!(names.dir.uploads(), 0);
        let data: Vec<u8> = book.published().iter().flatten().flat_map(|w| w.to_le_bytes()).collect();
        let told = published_in(&data, 0).unwrap();
        assert_eq!(told.entries.len(), 1);
        assert_eq!(told.ordered, [(first, Outcome::Done), (again, Outcome::Taken), (bad, Outcome::Proof), (never, Outcome::Unfinished)]);
        assert!(Outcome::ALL.iter().enumerate().all(|(i, o)| *o as usize == i));
    }

    #[test]
    fn archived_letters_survive_the_old_window_and_restore_without_envelopes() {
        let inst = [1, 2, 3, 4];
        let mut names = Arc::new(Names::new(&inst).unwrap());
        let size = names.to_bytes().len();
        let mut index = LetterIndex::default();
        let mut batches = vec![];
        for i in 0..17 {
            let mut book = Book::default();
            for j in 0..MOST {
                let n = i * MOST + j;
                book.letter(&mut names, &[n as u8; ENVELOPE_BYTES]).unwrap();
            }
            let bytes: Vec<_> = book.published().iter().flatten().flat_map(|w| w.to_le_bytes()).collect();
            batches.push(published_in(&bytes, 0).unwrap().letters);
        }
        let b = names.to_bytes();
        assert_eq!(b.len(), size);
        let restored = Names::from_bytes(&inst, &b).unwrap();
        assert_eq!(restored.to_bytes(), names.to_bytes());
        // One that has an envelope is no snapshot.
        assert_eq!(b[size - 4..], [0; 4]);
        assert!(Names::from_bytes(&inst, &[&b[..size - 4], &1u32.to_le_bytes()[..], &[42; ENVELOPE_BYTES]].concat()).is_none());
        let read = |i: u64| Ok(batches[i as usize].clone());
        let sent = restored.mail().1;
        let tail = index.page(17, sent, 269, read).unwrap();
        assert_eq!(tail.len(), 3);
        assert_eq!(tail[2].number, 271);
        let first = index.page(17, sent, 0, read).unwrap();
        assert_eq!(first.len(), 64);
        assert_eq!(first[0].envelope, [0; ENVELOPE_BYTES]);
        assert_eq!(index.page(17, sent, 63, read).unwrap()[1].number, 64);
        assert!(index.page(17, sent, sent, read).unwrap().is_empty());
        assert!(index.page(17, sent, 0, |_| Err("missing batch".into())).is_err());
        // A missing batch cannot turn an incomplete cache into a valid page.
        assert!(index.page(18, sent + 1, sent, |_| Err("missing batch".into())).is_err());
        let next = |i| if i == 17 { Ok(vec![vec![7; ENVELOPE_BYTES]]) } else { read(i) };
        assert_eq!(index.page(18, sent + 1, sent - 1, next).unwrap()[1].number, sent);
    }

    /// Letters are free, and a batch full of them still takes a name.
    #[test]
    fn letters_take_no_room_from_names() {
        let (mut book, mut names) = (Book::default(), Arc::new(Names::new(&[1, 2, 3, 4]).unwrap()));
        for n in 0..MOST {
            assert_eq!(book.letter(&mut names, &[7; ENVELOPE_BYTES]).unwrap(), n as u64);
        }
        assert!(book.letter(&mut names, &[7; ENVELOPE_BYTES]).unwrap_err().contains("all the letters"));
        // It is read, and refused for what it is.
        assert_eq!(book.name(&mut names, &[0; 8], BinZkProfile::Everyday80).unwrap_err(), "not a name's transaction");
    }
}
