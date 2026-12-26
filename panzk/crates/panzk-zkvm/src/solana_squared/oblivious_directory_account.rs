// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state of an account that is a directory of names, and what may be done to it (Lean `PanZk.Zkvm.ObliviousDirectoryAccount`).
//!
//! The account's commitment ([`Directory::commitment`]) is of the gaps between the registered keys, of the records, of the leases that run out, of the registrations that L1 ordered and that
//! wait here, of the key by which handles are evaluated, and of two counters. [`Directory::step`] is the only way from one state to the next:
//!
//! * a key is registered once, and a record is replaced by whoever acts for its owner, under the next number;
//! * what L1 ordered waits in a queue, in order. [`Action::DrainForced`] takes the oldest: it is registered, or there is a [`Receipt`] that says why not;
//! * **no batch is sealed while an entry of the queue is due** ([`Action::SealBatch`]);
//! * a handle's lease runs out by the clock, and its key is free again. Names of the other modes stay.
//!
//! An entry of the queue is committed to with its owner, its record and the digest of the payload that has its proof ([`Forced`]). A queue that named the key alone could be opened with another
//! proof, one that is no good, and the refusal of that would look like the refusal of what was sent.
//!
//! Whether a proof is good and whom a caller acts for is not this file's to say: [`Judge`] does. The commitments to the gaps and to the records are chains over all of them, so a new one
//! costs a pass over the directory. Whoever has to open one record under a root has the trees of `oblivious_naming`.

use std::collections::{BTreeSet, VecDeque};
use std::fmt;

use dsig_field::keccak::turboshake256;

use super::Digest;

type Hash = [u8; 32];

const STATE: &[u8] = b"DRGDIR/STATE/v2";
const GAP: &[u8] = b"DRGDIR/GAP/v2";
const RECORD: &[u8] = b"DRGDIR/REC/v2";
const WHEEL: &[u8] = b"DRGDIR/WHEEL/v2";
const FORCE: &[u8] = b"DRGDIR/FORCE/v2";
/// The ends of the keys' domain, neither of which is a name's.
const LEAST: Digest = [0; 50];
const MOST: Digest = [0xff; 50];
/// Bytes under [`Directory::commitment`].
pub const PREIMAGE: usize = 15 + 5 * 50 + 2 * 8;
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
    pub owner_pin: Hash,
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
    pub owner_pin: Hash,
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
    pub owner_pin: Hash,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
}

/// What an update asks its caller to be allowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Right {
    /// Another record of the same owner.
    Update,
    /// Another owner.
    Rotate,
}

#[derive(Clone, Debug)]
pub enum Action {
    /// With the proof that the key is of a name and that its owner registers it.
    Register(Registration, Vec<u8>),
    /// With what shows whom the caller acts for.
    Update(Update, Vec<u8>),
    /// L1 ordered this in the present slot.
    EnqueueForced(Forced),
    /// Take the oldest entry of the queue, with the payload that it commits to.
    DrainForced(Vec<u8>),
    AdvanceClock(u64),
    SealBatch(u64),
}

/// Who says what the directory cannot see for itself.
pub trait Judge {
    /// Whether `proof` shows the registration.
    fn registers(&self, r: &Registration, proof: &[u8]) -> bool;
    /// Whether `payload` is the one with this digest, and holds the registration and a proof that shows it. `None` for another payload than the entry's.
    fn forced(&self, f: &Forced, payload: &[u8]) -> Option<bool>;
    /// The principal for whom the caller that `shown` names has the right to do this to the key.
    fn acts_for(&self, u: &Update, right: Right, shown: &[u8]) -> Option<Hash>;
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
            entries: vec![], keys: BTreeSet::new(), wheel: vec![], queue: VecDeque::new(), spent: BTreeSet::new(), toprf_key, window: window.max(1), slot: 0, epoch: 0, batch_seq: 0,
        }
    }

    pub fn slot(&self) -> u64 {
        self.slot
    }

    pub fn batch_seq(&self) -> u64 {
        self.batch_seq
    }

    pub fn entry(&self, name_key: &Digest) -> Option<&Entry> {
        self.entries.iter().find(|e| e.name_key == *name_key)
    }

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

    /// What [`Self::commitment`] is of.
    pub fn preimage(&self) -> [u8; PREIMAGE] {
        let parts: [&[u8]; 8] =
            [STATE, &self.gap_root(), &self.record_root(), &self.wheel_commitment(), &self.queue_head(), &self.toprf_key, &self.epoch.to_le_bytes(), &self.batch_seq.to_le_bytes()];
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

    fn insert(&mut self, r: &Registration) {
        self.keys.insert(number(&r.name_key));
        self.spent.insert(r.fee_nullifier);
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
                if let Some(why) = self.refusal(judge.registers(r, proof), r) {
                    return Err(No::Refused(why));
                }
                self.insert(r);
            }
            Action::Update(u, shown) => {
                let slot = self.slot;
                let e = self.entries.iter_mut().find(|e| e.name_key == u.name_key).ok_or(No::NoSuchName)?;
                let right = if u.owner_pin == e.owner_pin { Right::Update } else { Right::Rotate };
                if judge.acts_for(u, right, shown) != Some(e.owner_pin) {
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
                let good = judge.forced(f, payload).ok_or(No::AnotherPayload)?;
                let why = self.refusal(good, &f.of);
                let f = self.queue.pop_front().expect("it was there");
                match why {
                    None => self.insert(&f.of),
                    Some(reason) => {
                        return Ok(Some(Receipt { enqueued_slot: f.enqueued_slot, settled_slot: self.slot, name_key: f.of.name_key, fee_nullifier: f.of.fee_nullifier, reason }));
                    }
                }
            }
            Action::AdvanceClock(to) => {
                if *to < self.slot {
                    return Err(No::SlotGoesBack);
                }
                self.slot = *to;
                let over: BTreeSet<Digest> = self.wheel.iter().filter(|w| w.expiry <= *to).map(|w| w.name_key).collect();
                if !over.is_empty() {
                    self.entries.retain(|e| !over.contains(&e.name_key));
                    self.wheel.retain(|w| !over.contains(&w.name_key));
                    self.keys.retain(|n| !over.contains(&number(n)));
                }
            }
            Action::SealBatch(at) => {
                if *at < self.slot {
                    return Err(No::SlotGoesBack);
                }
                if let Some(f) = self.queue.iter().find(|f| f.enqueued_slot.saturating_add(self.window) <= *at) {
                    return Err(No::Overdue { enqueued_slot: f.enqueued_slot });
                }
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

    /// A proof is good that is the fee's nullifier, a payload is its digest and then such a proof, and a caller shows who it acts for by its name.
    struct Plain;

    impl Judge for Plain {
        fn registers(&self, r: &Registration, proof: &[u8]) -> bool {
            proof == r.fee_nullifier
        }

        fn forced(&self, f: &Forced, payload: &[u8]) -> Option<bool> {
            let (digest, proof) = payload.split_at_checked(32)?;
            (digest == f.payload_digest).then(|| self.registers(&f.of, proof))
        }

        fn acts_for(&self, _: &Update, _: Right, shown: &[u8]) -> Option<Hash> {
            shown.try_into().ok()
        }
    }

    fn reg(k: u8, mode: Mode, lease_expiry: u64) -> Registration {
        let mut name_key = [0; 50];
        name_key[49] = k;
        Registration { name_key, mode, owner_pin: [k; 32], ciphertext_digest: [k ^ 1; 32], blob_digest: [k ^ 2; 32], lease_expiry, fee_nullifier: [k ^ 3; 32] }
    }

    fn register(r: &Registration) -> Action {
        Action::Register(r.clone(), r.fee_nullifier.to_vec())
    }

    fn forced(enqueued_slot: u64, of: Registration) -> (Forced, Vec<u8>) {
        let payload_digest = [of.owner_pin[0] ^ 9; 32];
        let payload = [payload_digest, of.fee_nullifier].concat();
        (Forced { enqueued_slot, of, payload_digest }, payload)
    }

    fn update(r: &Registration, seq: u64, owner_pin: Hash, lease_expiry: u64) -> Update {
        Update { name_key: r.name_key, seq, owner_pin, ciphertext_digest: [8; 32], blob_digest: [9; 32], lease_expiry }
    }

    /// Nothing changes where a step is refused.
    fn refused(d: &mut Directory, a: &Action) -> No {
        let before = d.clone();
        let no = d.step(&Plain, a).unwrap_err();
        assert_eq!(*d, before);
        no
    }

    /// The bytes by a TurboSHAKE256 and a directory that are not this file's (written from RFC 9861 and the layout above).
    #[test]
    fn the_commitment_has_the_bytes_it_says() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        assert_eq!(hex(&d.commitment()), "947c3a96c3a58593475a1964e72c46db4c1b169965540b060f447cf1b059b7ae8a3c5fe0ccd3ebe233868b89709b4a098a5e");
        d.step(&Plain, &register(&reg(9, Mode::GlobalHandle, 500))).unwrap();
        d.step(&Plain, &register(&reg(5, Mode::WebAttested, 0))).unwrap();
        d.step(&Plain, &Action::SealBatch(7)).unwrap();
        d.step(&Plain, &Action::EnqueueForced(forced(7, reg(6, Mode::GlobalHandle, 900)).0)).unwrap();
        assert_eq!(hex(&d.commitment()), "ac90e98866e12759bb423565c6fa839b32245635155a23f0b233bb79efd58b6c54be818f4ff2f61abc08d57582dc3a1e01f4");
    }

    fn hex(d: &Digest) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn a_key_is_registered_once_and_changed_by_its_owner_under_the_next_number() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        let r = reg(5, Mode::WebAttested, 0);
        assert_eq!(refused(&mut d, &Action::Register(r.clone(), vec![])), No::Refused(Refusal::Proof));
        d.step(&Plain, &register(&r)).unwrap();
        assert_eq!(refused(&mut d, &register(&r)), No::Refused(Refusal::KeyTaken));
        let twice = Registration { fee_nullifier: r.fee_nullifier, ..reg(6, Mode::WebAttested, 0) };
        assert_eq!(refused(&mut d, &register(&twice)), No::Refused(Refusal::FeeSpent));
        for name_key in [LEAST, MOST] {
            let end = Registration { name_key, ..reg(7, Mode::WebAttested, 0) };
            assert_eq!(refused(&mut d, &register(&end)), No::Refused(Refusal::KeyOutOfDomain));
        }
        let (mine, eves) = (r.owner_pin.to_vec(), vec![0xEE; 32]);
        assert_eq!(refused(&mut d, &Action::Update(update(&r, 2, [0xEE; 32], 0), eves.clone())), No::NotTheOwners);
        for seq in [0, 1, 3] {
            assert_eq!(refused(&mut d, &Action::Update(update(&r, seq, r.owner_pin, 0), mine.clone())), No::Seq { now: 1 });
        }
        d.step(&Plain, &Action::Update(update(&r, 2, [0xEE; 32], 0), mine.clone())).unwrap();
        assert_eq!(refused(&mut d, &Action::Update(update(&r, 3, r.owner_pin, 0), mine)), No::NotTheOwners, "it has another owner now");
        d.step(&Plain, &Action::Update(update(&r, 3, [0xEE; 32], 0), eves)).unwrap();
        assert_eq!(d.entry(&r.name_key).unwrap().seq, 3);
    }

    #[test]
    fn no_batch_is_sealed_while_an_entry_is_due() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        d.step(&Plain, &Action::SealBatch(100)).unwrap();
        let (good, with) = forced(100, reg(5, Mode::GlobalHandle, 1_000));
        assert_eq!(refused(&mut d, &Action::EnqueueForced(Forced { enqueued_slot: 84, ..good.clone() })), No::NotNow);
        d.step(&Plain, &Action::EnqueueForced(good.clone())).unwrap();
        // The same name again, and one with a proof that is no good.
        let (again, with_again) = forced(100, Registration { fee_nullifier: [77; 32], ..good.of.clone() });
        let (bad, mut with_bad) = forced(100, reg(6, Mode::GlobalHandle, 1_000));
        with_bad[40] ^= 1;
        d.step(&Plain, &Action::EnqueueForced(again)).unwrap();
        d.step(&Plain, &Action::EnqueueForced(bad)).unwrap();
        d.step(&Plain, &Action::SealBatch(115)).unwrap();
        assert_eq!(refused(&mut d, &Action::SealBatch(116)), No::Overdue { enqueued_slot: 100 });
        // Whoever makes the batch cannot have the oldest refused by showing something else.
        assert_eq!(refused(&mut d, &Action::DrainForced(with_bad.clone())), No::AnotherPayload);
        assert_eq!(d.step(&Plain, &Action::DrainForced(with)), Ok(None));
        assert_eq!(d.entry(&good.of.name_key).unwrap().seq, 1);
        assert_eq!(refused(&mut d, &Action::SealBatch(116)), No::Overdue { enqueued_slot: 100 });
        let why = |r: Option<Receipt>| r.map(|r| (r.enqueued_slot, r.settled_slot, r.reason)).unwrap();
        assert_eq!(why(d.step(&Plain, &Action::DrainForced(with_again)).unwrap()), (100, 115, Refusal::KeyTaken));
        assert_eq!(why(d.step(&Plain, &Action::DrainForced(with_bad)).unwrap()), (100, 115, Refusal::Proof));
        d.step(&Plain, &Action::SealBatch(116)).unwrap();
        assert_eq!(refused(&mut d, &Action::DrainForced(vec![])), No::QueueEmpty);
    }

    /// Two queues that differ in anything that decides what an entry does have two heads.
    #[test]
    fn the_queue_is_committed_with_all_that_an_entry_has() {
        let head = |f: Forced| {
            let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
            d.step(&Plain, &Action::EnqueueForced(f)).unwrap();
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
        let (handle, web) = (reg(5, Mode::GlobalHandle, 50), reg(4, Mode::WebAttested, 50));
        d.step(&Plain, &register(&web)).unwrap();
        let before = (d.gap_root(), d.record_root(), d.wheel_commitment());
        d.step(&Plain, &register(&handle)).unwrap();
        d.step(&Plain, &Action::Update(update(&handle, 2, handle.owner_pin, 60), handle.owner_pin.to_vec())).unwrap();
        d.step(&Plain, &Action::AdvanceClock(59)).unwrap();
        assert_eq!(d.len(), 2);
        assert_eq!(refused(&mut d, &Action::Update(update(&handle, 3, handle.owner_pin, 59), handle.owner_pin.to_vec())), No::LeaseOver);
        d.step(&Plain, &Action::AdvanceClock(60)).unwrap();
        assert_eq!((d.gap_root(), d.record_root(), d.wheel_commitment()), before, "the two gaps beside it are one again");
        assert_ne!(d.gap_root(), empty);
        assert_eq!(refused(&mut d, &Action::AdvanceClock(59)), No::SlotGoesBack);
        // Somebody else may have it, for a lease that is not over.
        let next = Registration { fee_nullifier: [70; 32], owner_pin: [71; 32], ..handle };
        assert_eq!(refused(&mut d, &register(&next)), No::Refused(Refusal::LeaseOver));
        d.step(&Plain, &register(&Registration { lease_expiry: 61, ..next })).unwrap();
    }
}
