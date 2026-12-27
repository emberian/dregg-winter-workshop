// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state of an account that is a directory of names, and what may be done to it (Lean `PanZk.Zkvm.ObliviousDirectoryAccount`).
//!
//! The account's commitment ([`Directory::commitment`]) is of the gaps between the registered keys, of the records, of the leases that run out, of the registrations that L1 ordered and that
//! wait here, of the key by which handles are evaluated, and of the spent fees, refusal receipts, clock, deadline policy and batch counters. [`Directory::step`] is the only way from one state to the next:
//!
//! * a key is registered once, and a record is replaced by whoever acts for its owner, under the next number;
//! * what L1 ordered waits in a queue, in order. [`Action::DrainForced`] takes the oldest: it is registered, or there is a [`Receipt`] that says why not;
//! * **neither the clock nor a batch comes to the slot in which an entry of the queue is due** ([`Action::AdvanceClock`], [`Action::SealBatch`]): it is taken before;
//! * a handle's lease runs out by the clock, and its key is free again. Names of the other modes stay.
//!
//! An entry of the queue is committed to with its owner, its record and the digest of the payload that has its proof ([`Forced`]). A queue that named the key alone could be opened with another
//! proof, one that is no good, and the refusal of that would look like the refusal of what was sent.
//!
//! The directory program supplies the registration verifier [`Judge`]. Updates verify the previous owner’s ML-DSA-44 signature here. The commitments to the gaps and to the records are chains over all of them, so a new one
//! costs a pass over the directory. Whoever has to open one record under a root has the trees of `oblivious_naming`.

use std::collections::{BTreeSet, VecDeque};
use std::fmt;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::turboshake256;
use oblivious_naming::{PrincipalPin, principal_pin};

use super::Digest;

type Hash = [u8; 32];

const STATE: &[u8] = b"DRGDIR/STATE/v3";
const GAP: &[u8] = b"DRGDIR/GAP/v2";
const RECORD: &[u8] = b"DRGDIR/REC/v2";
const WHEEL: &[u8] = b"DRGDIR/WHEEL/v2";
const FORCE: &[u8] = b"DRGDIR/FORCE/v2";
/// The ends of the keys' domain, neither of which is a name's.
const LEAST: Digest = [0; 50];
const MOST: Digest = [0xff; 50];
/// Bytes under [`Directory::commitment`].
pub const PREIMAGE: usize = 15 + 7 * 50 + 4 * 8;
/// Slots that an entry of the queue may wait.
pub const FORCE_WINDOW: u64 = 16;

fn hash(parts: &[&[u8]]) -> Digest {
    let mut out = [0; 50];
    turboshake256(&parts.concat(), 0x1f, &mut out);
    out
}

/// A key as a number: its bytes have the least first.
fn number(k: &Digest) -> Digest {
    let mut n = *k;
    n.reverse();
    n
}

/// How a name is found, and so whether its lease runs out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Mode {
    ScopedSecret = 0,
    ScopedPublic = 1,
    GlobalHandle = 2,
    WebAttested = 3,
}

/// What somebody registers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registration {
    pub name_key: Digest,
    pub mode: Mode,
    pub owner_pin: PrincipalPin,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
    pub fee_nullifier: Hash,
}

/// A name's record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub name_key: Digest,
    pub mode: Mode,
    /// 1 for the first, and one more with each change.
    pub seq: u64,
    pub owner_pin: PrincipalPin,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
}

/// A registration that L1 ordered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forced {
    pub enqueued_slot: u64,
    pub of: Registration,
    /// What L1's entry commits to: of the payload with the proof.
    pub payload_digest: Hash,
}

/// A change of a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Update {
    pub name_key: Digest,
    pub seq: u64,
    pub owner_pin: PrincipalPin,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
}

#[derive(Clone, Debug)]
pub enum Action {
    /// With the proof that the key is of a name and that its owner registers it.
    Register(Registration, Vec<u8>),
    /// With the previous owner’s canonical ML-DSA-44 key and signature.
    Update(Update, Vec<u8>),
    /// L1 ordered this in the present slot.
    EnqueueForced(Forced),
    /// Take the oldest entry of the queue, with the payload that it commits to.
    DrainForced(Vec<u8>),
    AdvanceClock(u64),
    SealBatch(u64),
}

/// Verifier fixed by the directory program. The returned pair must be the
/// mode and key derived from the *same* locator inside the verified proof.
/// The public statement includes the directory and current TOPRF commitment.
/// A submitter supplies only certificate bytes, never a verifier.
pub trait Judge {
    fn home(&self) -> Digest;
    fn certified_key(&self, toprf_key: &Digest, statement: &Digest, payload: &[u8]) -> Option<(Mode, Digest)>;
}

impl Registration {
    pub fn statement(&self, home: &Digest, toprf_key: &Digest) -> Digest {
        hash(&[
            b"DRGDIR/REGISTER/v3", home, toprf_key, &self.name_key, &[self.mode as u8], &self.owner_pin,
            &self.ciphertext_digest, &self.blob_digest, &self.lease_expiry.to_le_bytes(), &self.fee_nullifier,
        ])
    }

    fn certified(&self, judge: &impl Judge, top: &Digest, payload: &[u8]) -> bool {
        let statement = self.statement(&judge.home(), top);
        judge.certified_key(top, &statement, payload) == Some((self.mode, self.name_key))
    }
}

impl Forced {
    pub fn digest(payload: &[u8]) -> Hash {
        hash(&[b"DRGDIR/PAYLOAD/v3", payload])[..32].try_into().expect("32-byte prefix")
    }
}

/// ML-DSA-44 context for the signature on the replacement record.
pub const UPDATE_CONTEXT: &[u8] = b"DRGDIR/UPDATE/v3";

impl Update {
    pub fn digest(&self, home: &Digest) -> Digest {
        hash(&[
            UPDATE_CONTEXT, home, &self.name_key, &self.seq.to_le_bytes(), &self.owner_pin,
            &self.ciphertext_digest, &self.blob_digest, &self.lease_expiry.to_le_bytes(),
        ])
    }

    /// Canonical public key followed by the complete signature, with no trailing data.
    fn authorized(&self, home: &Digest, old: &PrincipalPin, shown: &[u8]) -> bool {
        let Some((pk, signature)) = shown.split_at_checked(MLDSA44_PK_LEN) else { return false };
        signature.len() == MLDSA44_SIG_LEN && principal_pin(pk) == *old
            && mldsa44_verify(pk, &self.digest(home), UPDATE_CONTEXT, signature)
    }
}

/// Why something was not registered. The order is the one in which they are looked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Refusal {
    Proof = 0,
    KeyOutOfDomain = 1,
    KeyTaken = 2,
    FeeSpent = 3,
    LeaseOver = 4,
}

/// An entry of the queue that was not registered, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub enqueued_slot: u64,
    pub settled_slot: u64,
    pub name_key: Digest,
    pub fee_nullifier: Hash,
    pub reason: Refusal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum No {
    Refused(Refusal),
    NoSuchName,
    /// The caller does not act for the owner.
    NotTheOwners,
    /// The record has another number than the one before the update's.
    Seq { now: u64 },
    LeaseOver,
    /// An entry of another slot than the present one.
    NotNow,
    QueueEmpty,
    /// Not the payload that the oldest entry commits to.
    AnotherPayload,
    SlotGoesBack,
    /// An entry of the queue has waited for as long as it may.
    Overdue { enqueued_slot: u64 },
}

impl fmt::Display for No {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            No::Refused(r) => write!(f, "not registered: {r:?}"),
            No::NoSuchName => write!(f, "nobody has this name"),
            No::NotTheOwners => write!(f, "the caller does not act for the name's owner"),
            No::Seq { now } => write!(f, "the record has the number {now}"),
            No::LeaseOver => write!(f, "a lease that is over"),
            No::NotNow => write!(f, "an entry of another slot"),
            No::QueueEmpty => write!(f, "nothing waits in the queue"),
            No::AnotherPayload => write!(f, "not the payload of the queue's oldest entry"),
            No::SlotGoesBack => write!(f, "a slot before the present one"),
            No::Overdue { enqueued_slot } => write!(f, "a registration that L1 ordered in slot {enqueued_slot} is due"),
        }
    }
}

/// A lease that runs out.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Lease {
    expiry: u64,
    name_key: Digest,
}

/// A directory between two steps. Lists are kept the oldest first; the chains of records and of leases begin with the newest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Directory {
    entries: Vec<Entry>,
    /// The registered keys as numbers.
    keys: BTreeSet<Digest>,
    wheel: Vec<Lease>,
    queue: VecDeque<Forced>,
    spent: BTreeSet<Hash>,
    nullifiers: Vec<Hash>,
    receipts: Vec<Receipt>,
    toprf_key: Digest,
    window: u64,
    slot: u64,
    pub epoch: u64,
    batch_seq: u64,
}

impl Directory {
    /// The directory of nobody.
    pub fn genesis(toprf_key: Digest, window: u64) -> Self {
        Directory {
            entries: vec![], keys: BTreeSet::new(), wheel: vec![], queue: VecDeque::new(), spent: BTreeSet::new(),
            nullifiers: vec![], receipts: vec![], toprf_key, window: window.max(1), slot: 0, epoch: 0, batch_seq: 0,
        }
    }

    pub fn slot(&self) -> u64 {
        self.slot
    }

    pub(super) fn top(&self) -> &Digest { &self.toprf_key }

    pub(super) fn has_spent(&self, fee: &Hash) -> bool { self.spent.contains(fee) }

    /// Last reachable clock, including it. A deadline beyond the word
    /// range permits the whole remaining interval.
    pub(super) fn last_clock(&self) -> u64 {
        self.queue.iter().map(|f| f.enqueued_slot.saturating_add(self.window - 1)).min().unwrap_or(u64::MAX)
    }

    pub fn batch_seq(&self) -> u64 {
        self.batch_seq
    }

    pub fn entry(&self, name_key: &Digest) -> Option<&Entry> {
        self.entries.iter().find(|e| e.name_key == *name_key)
    }

    /// In the compact snapshot's insertion order, after removing expired leases.
    pub(super) fn live_entries(&self) -> &[Entry] { &self.entries }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// What L1 ordered and nobody has taken yet, the oldest first.
    pub fn queue(&self) -> impl Iterator<Item = &Forced> {
        self.queue.iter()
    }

    /// The chain of the gaps, from the least key up.
    pub fn gap_root(&self) -> Digest {
        let ends = self.keys.iter().map(number).chain([MOST]);
        ends.fold((LEAST, LEAST), |(acc, lo), hi| (hash(&[GAP, &acc, &lo, &hi]), hi)).0
    }

    /// The chain of the records.
    pub fn record_root(&self) -> Digest {
        self.entries.iter().rev().fold(LEAST, |acc, e| {
            hash(&[RECORD, &acc, &e.name_key, &[e.mode as u8], &e.seq.to_le_bytes(), &e.owner_pin, &e.ciphertext_digest, &e.blob_digest, &e.lease_expiry.to_le_bytes()])
        })
    }

    /// The chain of the leases that run out.
    pub fn wheel_commitment(&self) -> Digest {
        self.wheel.iter().rev().fold(LEAST, |acc, w| hash(&[WHEEL, &acc, &w.expiry.to_le_bytes(), &w.name_key]))
    }

    /// The chain of the queue, from its oldest entry.
    pub fn queue_head(&self) -> Digest {
        self.queue.iter().fold(LEAST, |acc, i| {
            let r = &i.of;
            hash(&[
                FORCE, &acc, &i.enqueued_slot.to_le_bytes(), &r.name_key, &[r.mode as u8], &r.fee_nullifier, &r.owner_pin, &r.ciphertext_digest, &r.blob_digest, &r.lease_expiry.to_le_bytes(),
                &i.payload_digest,
            ])
        })
    }

    /// As in Lean, histories are chained from the newest to the oldest.
    pub fn nullifier_root(&self) -> Digest {
        self.nullifiers.iter().rev().fold(LEAST, |acc, nf| hash(&[b"DRGDIR/NF/v3", &acc, nf]))
    }

    pub fn receipts(&self) -> &[Receipt] {
        &self.receipts
    }

    pub fn receipts_root(&self) -> Digest {
        self.receipts.iter().rev().fold(LEAST, |acc, r| {
            hash(&[
                b"DRGDIR/RECEIPT/v3", &acc, &r.enqueued_slot.to_le_bytes(), &r.settled_slot.to_le_bytes(),
                &r.name_key, &r.fee_nullifier, &[r.reason as u8],
            ])
        })
    }

    /// What [`Self::commitment`] is of.
    pub fn preimage(&self) -> [u8; PREIMAGE] {
        let parts: [&[u8]; 12] = [
            STATE, &self.gap_root(), &self.record_root(), &self.wheel_commitment(), &self.queue_head(),
            &self.toprf_key, &self.epoch.to_le_bytes(), &self.batch_seq.to_le_bytes(),
            &self.nullifier_root(), &self.receipts_root(), &self.slot.to_le_bytes(), &self.window.to_le_bytes(),
        ];
        parts.concat().try_into().expect("parts of fixed lengths")
    }

    /// The account's commitment.
    pub fn commitment(&self) -> Digest {
        hash(&[&self.preimage()])
    }

    fn refusal(&self, good: bool, r: &Registration) -> Option<Refusal> {
        if !good {
            Some(Refusal::Proof)
        } else if r.name_key == LEAST || r.name_key == MOST {
            Some(Refusal::KeyOutOfDomain)
        } else if self.keys.contains(&number(&r.name_key)) {
            Some(Refusal::KeyTaken)
        } else if self.spent.contains(&r.fee_nullifier) {
            Some(Refusal::FeeSpent)
        } else if r.mode == Mode::GlobalHandle && r.lease_expiry <= self.slot {
            Some(Refusal::LeaseOver)
        } else {
            None
        }
    }

    /// Whether the clock may come to `slot`: it does not go back, and nothing in the queue is due by then.
    fn may_reach(&self, slot: u64) -> Result<(), No> {
        if slot < self.slot {
            return Err(No::SlotGoesBack);
        }
        match self.queue.iter().find(|f| slot.saturating_sub(f.enqueued_slot) >= self.window) {
            Some(f) => Err(No::Overdue { enqueued_slot: f.enqueued_slot }),
            None => Ok(()),
        }
    }

    fn insert(&mut self, r: &Registration) {
        self.keys.insert(number(&r.name_key));
        self.spent.insert(r.fee_nullifier);
        self.nullifiers.push(r.fee_nullifier);
        if r.mode == Mode::GlobalHandle {
            self.wheel.push(Lease { expiry: r.lease_expiry, name_key: r.name_key });
        }
        self.entries.push(Entry {
            name_key: r.name_key,
            mode: r.mode,
            seq: 1,
            owner_pin: r.owner_pin,
            ciphertext_digest: r.ciphertext_digest,
            blob_digest: r.blob_digest,
            lease_expiry: r.lease_expiry,
        });
    }

    /// Do `action`, or leave everything as it was. A receipt is of an entry of the queue that was taken and not registered.
    pub fn step(&mut self, judge: &impl Judge, action: &Action) -> Result<Option<Receipt>, No> {
        match action {
            Action::Register(r, proof) => {
                if let Some(why) = self.refusal(r.certified(judge, &self.toprf_key, proof), r) {
                    return Err(No::Refused(why));
                }
                self.insert(r);
            }
            Action::Update(u, shown) => {
                let slot = self.slot;
                let e = self.entries.iter_mut().find(|e| e.name_key == u.name_key).ok_or(No::NoSuchName)?;
                if !u.authorized(&judge.home(), &e.owner_pin, shown) {
                    return Err(No::NotTheOwners);
                }
                if e.seq.checked_add(1) != Some(u.seq) {
                    return Err(No::Seq { now: e.seq });
                }
                if e.mode == Mode::GlobalHandle {
                    if u.lease_expiry <= slot {
                        return Err(No::LeaseOver);
                    }
                    self.wheel.iter_mut().filter(|w| w.name_key == u.name_key).for_each(|w| w.expiry = u.lease_expiry);
                }
                (e.seq, e.owner_pin, e.ciphertext_digest, e.blob_digest, e.lease_expiry) = (u.seq, u.owner_pin, u.ciphertext_digest, u.blob_digest, u.lease_expiry);
            }
            Action::EnqueueForced(f) => {
                if f.enqueued_slot != self.slot {
                    return Err(No::NotNow);
                }
                self.queue.push_back(f.clone());
            }
            Action::DrainForced(payload) => {
                let f = self.queue.front().ok_or(No::QueueEmpty)?;
                if Forced::digest(payload) != f.payload_digest {
                    return Err(No::AnotherPayload);
                }
                let good = f.of.certified(judge, &self.toprf_key, payload);
                let why = self.refusal(good, &f.of);
                let f = self.queue.pop_front().expect("it was there");
                match why {
                    None => self.insert(&f.of),
                    Some(reason) => {
                        let receipt = Receipt { enqueued_slot: f.enqueued_slot, settled_slot: self.slot, name_key: f.of.name_key, fee_nullifier: f.of.fee_nullifier, reason };
                        self.receipts.push(receipt.clone());
                        return Ok(Some(receipt));
                    }
                }
            }
            Action::AdvanceClock(to) => {
                self.may_reach(*to)?;
                self.slot = *to;
                let over: BTreeSet<Digest> = self.wheel.iter().filter(|w| w.expiry <= *to).map(|w| w.name_key).collect();
                if !over.is_empty() {
                    self.entries.retain(|e| !over.contains(&e.name_key));
                    self.wheel.retain(|w| !over.contains(&w.name_key));
                    self.keys.retain(|n| !over.contains(&number(n)));
                }
            }
            Action::SealBatch(at) => {
                self.may_reach(*at)?;
                self.slot = *at;
                self.batch_seq = self.batch_seq.wrapping_add(1);
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    // This fixture models a trusted certificate issuer. The account only
    // receives its public key. The owner's update key is independent.
    struct Issuer;
    const HOME: Digest = [11; 50];
    const TOP: Digest = [1; 50];
    const CERT: &[u8] = b"test/locator/v3";

    fn sign(key: u8, msg: &[u8], ctx: &[u8]) -> Vec<u8> {
        let (mut pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[key; 32]);
        pk.extend(ml_dsa_sign_deterministic(&sk, msg, ctx).unwrap());
        pk
    }

    fn pin(key: u8) -> PrincipalPin {
        principal_pin(&ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[key; 32]).0)
    }

    impl Judge for Issuer {
        fn home(&self) -> Digest { HOME }

        fn certified_key(&self, top: &Digest, statement: &Digest, proof: &[u8]) -> Option<(Mode, Digest)> {
            let (derived, signed) = proof.split_at_checked(51)?;
            let (pk, sig) = signed.split_at_checked(MLDSA44_PK_LEN)?;
            let mode = match derived[0] {
                0 => Mode::ScopedSecret,
                1 => Mode::ScopedPublic,
                2 => Mode::GlobalHandle,
                3 => Mode::WebAttested,
                _ => return None,
            };
            let msg = hash(&[top, statement, derived]);
            (principal_pin(pk) == pin(77) && mldsa44_verify(pk, &msg, CERT, sig))
                .then(|| (mode, derived[1..].try_into().unwrap()))
        }
    }

    fn certificate(r: &Registration, mode: Mode, key: Digest) -> Vec<u8> {
        let mut derived = vec![mode as u8];
        derived.extend(key);
        derived.extend(sign(77, &hash(&[&TOP, &r.statement(&HOME, &TOP), &derived]), CERT));
        derived
    }

    fn signed(u: Update, owner: u8) -> Action {
        let shown = sign(owner, &u.digest(&HOME), UPDATE_CONTEXT);
        Action::Update(u, shown)
    }

    fn reg(k: u8, mode: Mode, lease_expiry: u64) -> Registration {
        let mut name_key = [0; 50];
        name_key[49] = k;
        Registration { name_key, mode, owner_pin: [k; 32], ciphertext_digest: [k ^ 1; 32], blob_digest: [k ^ 2; 32], lease_expiry, fee_nullifier: [k ^ 3; 32] }
    }

    fn register(r: &Registration) -> Action {
        Action::Register(r.clone(), certificate(r, r.mode, r.name_key))
    }

    fn forced(enqueued_slot: u64, of: Registration) -> (Forced, Vec<u8>) {
        let payload = certificate(&of, of.mode, of.name_key);
        let payload_digest = Forced::digest(&payload);
        (Forced { enqueued_slot, of, payload_digest }, payload)
    }

    fn update(r: &Registration, seq: u64, owner_pin: Hash, lease_expiry: u64) -> Update {
        Update { name_key: r.name_key, seq, owner_pin, ciphertext_digest: [8; 32], blob_digest: [9; 32], lease_expiry }
    }

    /// Nothing changes where a step is refused.
    fn refused(d: &mut Directory, a: &Action) -> No {
        let before = d.clone();
        let no = d.step(&Issuer, a).unwrap_err();
        assert_eq!(*d, before);
        no
    }

    /// The bytes by a TurboSHAKE256 and a directory that are not this file's (written from RFC 9861 and the layout above).
    #[test]
    fn the_commitment_has_the_bytes_it_says() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        assert_eq!(hex(&d.commitment()), "0ceefb00eef02c10ba1c269d3e6034e475166090e457c60e683fe7abeeb257bbc119b82a374d5269f37e44b22bfa74456fa2");
        d.step(&Issuer, &register(&reg(9, Mode::GlobalHandle, 500))).unwrap();
        d.step(&Issuer, &register(&reg(5, Mode::WebAttested, 0))).unwrap();
        d.step(&Issuer, &Action::SealBatch(7)).unwrap();
        let f = Forced { enqueued_slot: 7, of: reg(6, Mode::GlobalHandle, 900), payload_digest: [15; 32] };
        d.step(&Issuer, &Action::EnqueueForced(f)).unwrap();
        assert_eq!(hex(&d.commitment()), "daa9b6233ff1d7c10a9ad405d07a977f80b92c1391cabc82b6378c38e633d3942d4a8c7ebb16432dd455d6e9d3eb18e38813");
        d.queue.front_mut().unwrap().payload_digest = Forced::digest(&[]);
        d.step(&Issuer, &Action::DrainForced(vec![])).unwrap();
        assert_eq!(hex(&d.commitment()), "1cbbaff53e0af751f668778c06ad738f58841d469df517ae89660bda185d9f95d94d27d58cf29269db2f078fb58057f6c99f");
    }

    fn hex(d: &Digest) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn a_key_is_registered_once_and_changed_by_its_owner_under_the_next_number() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        let r = Registration { owner_pin: pin(5), ..reg(5, Mode::WebAttested, 0) };
        assert_eq!(refused(&mut d, &Action::Register(r.clone(), vec![])), No::Refused(Refusal::Proof));
        d.step(&Issuer, &register(&r)).unwrap();
        assert_eq!(refused(&mut d, &register(&r)), No::Refused(Refusal::KeyTaken));
        let twice = Registration { fee_nullifier: r.fee_nullifier, ..reg(6, Mode::WebAttested, 0) };
        assert_eq!(refused(&mut d, &register(&twice)), No::Refused(Refusal::FeeSpent));
        for name_key in [LEAST, MOST] {
            let end = Registration { name_key, ..reg(7, Mode::WebAttested, 0) };
            assert_eq!(refused(&mut d, &register(&end)), No::Refused(Refusal::KeyOutOfDomain));
        }
        for seq in [0, 1, 3] {
            assert_eq!(refused(&mut d, &signed(update(&r, seq, r.owner_pin, 0), 5)), No::Seq { now: 1 });
        }
        let u = update(&r, 2, pin(6), 0);
        assert_eq!(refused(&mut d, &signed(u.clone(), 6)), No::NotTheOwners);
        let shown = sign(5, &u.digest(&HOME), UPDATE_CONTEXT);
        for changed in [
            Update { seq: 3, ..u.clone() },
            Update { owner_pin: pin(7), ..u.clone() },
            Update { ciphertext_digest: [11; 32], ..u.clone() },
            Update { blob_digest: [12; 32], ..u.clone() },
            Update { lease_expiry: 1, ..u.clone() },
        ] {
            assert_eq!(refused(&mut d, &Action::Update(changed, shown.clone())), No::NotTheOwners);
        }
        let mut extended = shown.clone();
        extended.push(0);
        for wrong in [r.owner_pin.to_vec(), extended, sign(5, &u.digest(&[0; 50]), UPDATE_CONTEXT)] {
            assert_eq!(refused(&mut d, &Action::Update(u.clone(), wrong)), No::NotTheOwners);
        }
        let mut alias = d.clone();
        alias.entries[0].owner_pin[31] ^= 1;
        assert_eq!(refused(&mut alias, &Action::Update(u.clone(), shown.clone())), No::NotTheOwners);
        d.step(&Issuer, &Action::Update(u.clone(), shown)).unwrap();
        assert_eq!(refused(&mut d, &signed(update(&r, 3, r.owner_pin, 0), 5)), No::NotTheOwners);
        d.step(&Issuer, &signed(update(&r, 3, pin(6), 0), 6)).unwrap();
        assert_eq!(d.entry(&r.name_key).unwrap().seq, 3);
    }

    #[test]
    fn registration_certifies_the_exact_derivation_and_payload() {
        let mut d = Directory::genesis(TOP, FORCE_WINDOW);
        let r = reg(3, Mode::GlobalHandle, 32);
        let proof = certificate(&r, r.mode, r.name_key);
        for changed in [
            Registration { mode: Mode::ScopedPublic, ..r.clone() },
            Registration { owner_pin: pin(4), ..r.clone() },
            Registration { fee_nullifier: [45; 32], ..r.clone() },
            Registration { name_key: [9; 50], ..r.clone() },
            Registration { ciphertext_digest: [1; 32], ..r.clone() },
            Registration { blob_digest: [8; 32], ..r.clone() },
            Registration { lease_expiry: 33, ..r.clone() },
        ] {
            assert_eq!(refused(&mut d, &Action::Register(changed, proof.clone())), No::Refused(Refusal::Proof));
        }
        // A verified, but different, derivation cannot authorize this mode or key.
        for other in [certificate(&r, Mode::ScopedSecret, r.name_key), certificate(&r, r.mode, [9; 50])] {
            assert_eq!(refused(&mut d, &Action::Register(r.clone(), other)), No::Refused(Refusal::Proof));
        }
        let mut other = Directory::genesis([3; 50], FORCE_WINDOW);
        assert_eq!(refused(&mut other, &Action::Register(r.clone(), proof)), No::Refused(Refusal::Proof));
    }

    #[test]
    fn spent_fees_receipts_slot_and_deadline_change_the_commitment() {
        let mut d = Directory::genesis(TOP, FORCE_WINDOW);
        let base = d.commitment();
        assert_ne!(base, Directory::genesis(TOP, FORCE_WINDOW + 1).commitment());
        d.step(&Issuer, &Action::AdvanceClock(1)).unwrap();
        assert_ne!(base, d.commitment());
        let r = reg(2, Mode::GlobalHandle, 2);
        d.step(&Issuer, &register(&r)).unwrap();
        d.step(&Issuer, &Action::AdvanceClock(2)).unwrap();
        let mut clean = Directory::genesis(TOP, FORCE_WINDOW);
        clean.step(&Issuer, &Action::AdvanceClock(2)).unwrap();
        assert_eq!(clean.record_root(), d.record_root());
        assert_ne!(clean.commitment(), d.commitment());
        let before = d.commitment();
        let (f, payload) = forced(2, r);
        d.step(&Issuer, &Action::EnqueueForced(f)).unwrap();
        let receipt = d.step(&Issuer, &Action::DrainForced(payload)).unwrap().unwrap();
        assert_eq!(receipt.reason, Refusal::FeeSpent);
        assert_eq!(d.receipts(), &[receipt]);
        assert_ne!(d.commitment(), before);
        let after = d.commitment();
        d.receipts[0].reason = Refusal::Proof;
        assert_ne!(d.commitment(), after);
    }

    #[test]
    fn no_batch_is_sealed_while_an_entry_is_due() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        d.step(&Issuer, &Action::SealBatch(100)).unwrap();
        let (good, with) = forced(100, reg(5, Mode::GlobalHandle, 1_000));
        assert_eq!(refused(&mut d, &Action::EnqueueForced(Forced { enqueued_slot: 84, ..good.clone() })), No::NotNow);
        d.step(&Issuer, &Action::EnqueueForced(good.clone())).unwrap();
        // The same name again, and one with a proof that is no good.
        let (again, with_again) = forced(100, Registration { fee_nullifier: [77; 32], ..good.of.clone() });
        let (mut bad, mut with_bad) = forced(100, reg(6, Mode::GlobalHandle, 1_000));
        with_bad[40] ^= 1;
        bad.payload_digest = Forced::digest(&with_bad);
        d.step(&Issuer, &Action::EnqueueForced(again)).unwrap();
        d.step(&Issuer, &Action::EnqueueForced(bad)).unwrap();
        d.step(&Issuer, &Action::SealBatch(115)).unwrap();
        assert_eq!(refused(&mut d, &Action::SealBatch(116)), No::Overdue { enqueued_slot: 100 });
        // Nor does the clock skip the window.
        assert_eq!(refused(&mut d, &Action::AdvanceClock(1_000)), No::Overdue { enqueued_slot: 100 });
        // Whoever makes the batch cannot have the oldest refused by showing something else.
        assert_eq!(refused(&mut d, &Action::DrainForced(with_bad.clone())), No::AnotherPayload);
        assert_eq!(d.step(&Issuer, &Action::DrainForced(with)), Ok(None));
        assert_eq!(d.entry(&good.of.name_key).unwrap().seq, 1);
        assert_eq!(refused(&mut d, &Action::SealBatch(116)), No::Overdue { enqueued_slot: 100 });
        let why = |r: Option<Receipt>| r.map(|r| (r.enqueued_slot, r.settled_slot, r.reason)).unwrap();
        assert_eq!(why(d.step(&Issuer, &Action::DrainForced(with_again)).unwrap()), (100, 115, Refusal::KeyTaken));
        assert_eq!(why(d.step(&Issuer, &Action::DrainForced(with_bad)).unwrap()), (100, 115, Refusal::Proof));
        d.step(&Issuer, &Action::SealBatch(116)).unwrap();
        assert_eq!(refused(&mut d, &Action::DrainForced(vec![])), No::QueueEmpty);
    }

    /// Two queues that differ in anything that decides what an entry does have two heads.
    #[test]
    fn the_queue_is_committed_with_all_that_an_entry_has() {
        let head = |f: Forced| {
            let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
            d.step(&Issuer, &Action::EnqueueForced(f)).unwrap();
            (d.queue_head(), d.commitment())
        };
        let f = forced(0, reg(5, Mode::GlobalHandle, 1_000)).0;
        let with = |g: &dyn Fn(&mut Forced)| {
            let mut x = f.clone();
            g(&mut x);
            head(x)
        };
        let all = [
            head(f.clone()),
            with(&|x| x.payload_digest[0] ^= 1),
            with(&|x| x.of.owner_pin[0] ^= 1),
            with(&|x| x.of.ciphertext_digest[0] ^= 1),
            with(&|x| x.of.blob_digest[0] ^= 1),
            with(&|x| x.of.lease_expiry += 1),
            with(&|x| x.of.fee_nullifier[0] ^= 1),
            with(&|x| x.of.name_key[0] ^= 1),
            with(&|x| x.of.mode = Mode::WebAttested),
        ];
        assert_eq!(all.iter().collect::<BTreeSet<_>>().len(), all.len());
    }

    #[test]
    fn a_handle_goes_back_when_its_lease_is_over_and_no_other_name_does() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        let empty = d.gap_root();
        let (handle, web) = (Registration { owner_pin: pin(5), ..reg(5, Mode::GlobalHandle, 50) }, reg(4, Mode::WebAttested, 50));
        d.step(&Issuer, &register(&web)).unwrap();
        let before = (d.gap_root(), d.record_root(), d.wheel_commitment());
        d.step(&Issuer, &register(&handle)).unwrap();
        d.step(&Issuer, &signed(update(&handle, 2, handle.owner_pin, 60), 5)).unwrap();
        d.step(&Issuer, &Action::AdvanceClock(59)).unwrap();
        assert_eq!(d.len(), 2);
        assert_eq!(refused(&mut d, &signed(update(&handle, 3, handle.owner_pin, 59), 5)), No::LeaseOver);
        d.step(&Issuer, &Action::AdvanceClock(60)).unwrap();
        assert_eq!((d.gap_root(), d.record_root(), d.wheel_commitment()), before, "the two gaps beside it are one again");
        assert_ne!(d.gap_root(), empty);
        assert_eq!(refused(&mut d, &Action::AdvanceClock(59)), No::SlotGoesBack);
        // Somebody else may have it, for a lease that is not over.
        let next = Registration { fee_nullifier: [70; 32], owner_pin: [71; 32], ..handle };
        assert_eq!(refused(&mut d, &register(&next)), No::Refused(Refusal::LeaseOver));
        d.step(&Issuer, &register(&Registration { lease_expiry: 61, ..next })).unwrap();
    }
}
