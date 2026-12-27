// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registrations that L1 orders, for whom no sequencer takes in.
//!
//! An entry of L1's queue holds [`PAYLOAD`] bytes and a transaction of a name has a hundred thousand, so it goes in as several entries. The first is the **manifest**, the digests of all parts; its own
//! digest is what the upload goes by. Each **part** says of which upload it is and at which place. A part that is not what the manifest says is nothing, whoever sent it, so nobody can spoil
//! an upload that is not theirs, and anybody may send what is missing. Parts come in any order, but after their manifest. Every part but the last is full, so a transaction has one manifest
//! and an upload's name says which transaction it is.
//!
//! When the last part is there the transaction is in the directory's queue, from the slot of the batch that took the part in ([`ObliviousDirectory::finalize_epoch`]). What waits is under the
//! directory's root.
//!
//! **An upload's time is counted in entries of L1's queue.** One that is not whole when [`UPLOAD_ENTRIES`] more entries have been taken in after its manifest is dropped. Slots of the ledger
//! do not count: whoever makes the batches says how many entries a slot takes in, and L1 asks only that the queue moves, so by slots an upload's time could be let run out while its parts wait on
//! L1. By entries, an upload ends early only where that many entries of others are between its manifest and its last part in L1's own order.

use super::*;

/// Bytes of an entry of L1's queue, at most.
pub const PAYLOAD: usize = 2_560;
/// Parts of an upload, at most: enough for a uniform proof of 128 bits, and not for one of `MicroVoleith`.
pub const MOST_PARTS: usize = 64;
/// Entries of L1's queue after a manifest among which its parts have to be. Whoever would keep an upload from its end has to put this many entries of their own among its parts, in the order
/// that L1 gives them. No more manifests than this are under way at once, and what is kept of uploads is five megabytes at most.
pub const UPLOAD_ENTRIES: u64 = 2_048;
const MANIFEST: &[u8; 8] = b"DRGNFRM1";
const LEASE: &[u8; 8] = b"DRGNFRM2";
const PART: &[u8; 8] = b"DRGNFRP1";
const PART_HEAD: usize = 8 + 32 + 2;
/// Bytes of the transaction in a part.
pub const PART_BYTES: usize = PAYLOAD - PART_HEAD;

const UPLOAD_TAG: &[u8] = b"DRGNAME/UPLOAD/v1";
const PART_TAG: &[u8] = b"DRGNAME/UPLOAD-PART/v1";

type Id = [u8; 32];

/// An upload that is not whole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Upload {
    id: Id,
    lease: bool,
    /// The place of its manifest in L1's queue.
    since: u64,
    digests: Vec<Id>,
    parts: Vec<Option<Vec<u8>>>,
}

/// What an entry of L1's queue was to the directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Taken {
    /// A complete v2 payload for the ledger's compact directory.
    Compact(Id, Vec<u8>, bool),
    /// It is no part of an upload that is under way, or is there already.
    Nothing,
    /// The upload goes on.
    Kept,
    /// The upload is whole, and its transaction is the last of the queue.
    Queued(Id),
    /// The upload is whole and is no transaction, or the queue is full.
    Bad(Id),
}

/// Whether an entry of L1's queue is for the directory.
pub fn is_forced(payload: &[u8]) -> bool {
    payload.starts_with(MANIFEST) || payload.starts_with(LEASE) || payload.starts_with(PART)
}

fn part_digest(place: u16, body: &[u8]) -> Id {
    tshake32(&[PART_TAG, &place.to_le_bytes(), body])
}

/// The entries by which `tx` ([`ZeroRevealTx::to_bytes`]) goes in, the manifest first, and what the upload goes by. `None` for one with too many parts.
pub fn upload(tx: &[u8]) -> Option<(Id, Vec<Vec<u8>>)> {
    parts_for(tx, MANIFEST)
}

/// Submit the fee with the manifest. The distinct ID prevents an unpaid
/// copy of a part or manifest from consuming a paid upload.
pub fn lease_upload(tx: &[u8]) -> Option<(Id, Vec<Vec<u8>>)> {
    parts_for(tx, LEASE)
}

fn parts_for(tx: &[u8], header: &[u8; 8]) -> Option<(Id, Vec<Vec<u8>>)> {
    let bodies: Vec<&[u8]> = tx.chunks(PART_BYTES).collect();
    if bodies.is_empty() || bodies.len() > MOST_PARTS {
        return None;
    }
    let mut manifest = header.to_vec();
    bodies.iter().zip(0u16..).for_each(|(b, i)| manifest.extend(part_digest(i, b)));
    let id = tshake32(&[UPLOAD_TAG, &manifest]);
    let part = |(b, i): (&&[u8], u16)| [&PART[..], &id, &i.to_le_bytes(), b].concat();
    let parts: Vec<_> = bodies.iter().zip(0u16..).map(part).collect();
    Some((id, [vec![manifest], parts].concat()))
}

impl Upload {
    fn begin(manifest: &[u8], since: u64) -> Option<Self> {
        let lease = manifest.starts_with(LEASE);
        let (digests, []) = manifest.strip_prefix(if lease { LEASE } else { MANIFEST })?.as_chunks::<32>() else { return None };
        (1..=MOST_PARTS).contains(&digests.len()).then(|| Upload { id: tshake32(&[UPLOAD_TAG, manifest]), lease, since, digests: digests.to_vec(), parts: vec![None; digests.len()] })
    }

    /// The parts themselves are the manifest's, so which of them are here says all.
    pub(crate) fn link(&self, acc: &Id) -> Id {
        let here: Vec<u8> = self.parts.iter().map(|p| u8::from(p.is_some())).collect();
        tshake32(&[UPLOAD_TAG, acc, &self.id, &self.since.to_le_bytes(), &here])
    }

    pub(crate) fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.since.to_le_bytes());
        out.extend(((self.digests.len() as u32) | ((self.lease as u32) << 31)).to_le_bytes());
        self.digests.iter().for_each(|d| out.extend(d));
        for p in &self.parts {
            let p = p.as_deref().unwrap_or_default();
            out.extend((p.len() as u32).to_le_bytes());
            out.extend(p);
        }
    }

    pub(crate) fn read(r: &mut wire::Reader<'_>) -> Option<Self> {
        let (since, count) = (r.u64()?, r.u32()?);
        let header = if count >> 31 == 1 { LEASE } else { MANIFEST };
        let n = (count & 0x7fff_ffff) as usize;
        if n > MOST_PARTS {
            return None;
        }
        let mut u = Self::begin(&[header, r.take(32 * n)?].concat(), since)?;
        for (i, (p, d)) in u.parts.iter_mut().zip(&u.digests).enumerate() {
            let len = r.u32()? as usize;
            let body = r.take(len)?;
            if len != 0 {
                *p = Some(body.to_vec()).filter(|b| part_digest(i as u16, b) == *d);
                p.as_ref()?;
            }
        }
        Some(u)
    }
}

impl ObliviousDirectory {
    /// Uploads that are not whole.
    pub fn uploads(&self) -> usize {
        self.uploads.len()
    }

    /// Take in the entry at `place` of L1's queue, in the ledger's slot `slot`.
    pub fn take_forced(&mut self, payload: &[u8], place: u64, slot: u64) -> Taken {
        self.take_inbox(payload, place, slot, false)
    }

    /// The caller has already credited the configured treasury from this
    /// exact L1 entry when paid is true. No payment flag comes from the wire.
    pub fn take_inbox(&mut self, payload: &[u8], place: u64, slot: u64, paid: bool) -> Taken {
        if payload.len() > PAYLOAD || (payload.starts_with(LEASE) && !paid) {
            return Taken::Nothing;
        }
        if let Some(u) = Upload::begin(payload, place) {
            if self.uploads.iter().any(|x| x.id == u.id) {
                return Taken::Nothing;
            }
            self.uploads.push(u);
            self.advance_generation();
            return Taken::Kept;
        }
        let Some((head, body)) = payload.split_at_checked(PART_HEAD).filter(|(h, b)| h.starts_with(PART) && !b.is_empty()) else { return Taken::Nothing };
        let part = u16::from_le_bytes([head[40], head[41]]);
        let Some(at) = self.uploads.iter().position(|u| u.id[..] == head[8..40]) else { return Taken::Nothing };
        let u = &mut self.uploads[at];
        let i = usize::from(part);
        // A part that is short and not the last would be of another manifest for the same transaction.
        let whole = body.len() == PART_BYTES || i + 1 == u.digests.len();
        if u.over(place) || !whole || u.digests.get(i) != Some(&part_digest(part, body)) || u.parts[i].is_some() {
            return Taken::Nothing;
        }
        u.parts[i] = Some(body.to_vec());
        self.advance_generation();
        if self.uploads[at].parts.iter().any(Option::is_none) {
            return Taken::Kept;
        }
        let u = self.uploads.remove(at);
        let bytes: Vec<u8> = u.parts.into_iter().flatten().flatten().collect();
        if bytes.starts_with(b"DRGNAM02") {
            return Taken::Compact(u.id, bytes, u.lease);
        }
        let tx = ZeroRevealTx::from_bytes(&bytes);
        match tx.map(|tx| self.enqueue_forced_at(tx, slot)) {
            Some(Ok(_)) => Taken::Queued(u.id),
            _ => Taken::Bad(u.id),
        }
    }

    /// Whether an upload has run out of entries where the next of L1's queue is the one at `place`.
    pub fn uploads_over(&self, place: u64) -> bool {
        self.uploads.iter().any(|u| u.over(place))
    }

    /// Drop them, and say which.
    pub fn drop_uploads(&mut self, place: u64) -> Vec<Id> {
        let over: Vec<Id> = self.uploads.iter().filter(|u| u.over(place)).map(|u| u.id).collect();
        if !over.is_empty() {
            self.uploads.retain(|u| !u.over(place));
            self.advance_generation();
        }
        over
    }
}

impl Upload {
    /// Whether the entry at `place` of L1's queue is too late for it.
    fn over(&self, place: u64) -> bool {
        self.since.saturating_add(UPLOAD_ENTRIES) < place
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SCOPE: [u8; 32] = [7; 32];
    const TIER: ZeroRevealProofBackend = ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128);

    fn dir() -> ObliviousDirectory {
        ObliviousDirectory::new(SCOPE, 20, 16).unwrap()
    }

    fn tx(name: &str) -> ZeroRevealTx {
        let payment = dsig_realcrypto::mlkem_diversified::Wallet::from_seed(&[1; 32], &[1; 32]);
        let payment = payment.address(&payment.index(&[0; 8])).0;
        let job = job::Job { secret: [3; 32], random: [4; 32], scope: SCOPE, guardians: [0; 32], replaces: None, account: [1; 32], solana: [1; 32], payment, name: name.into() };
        ZeroRevealTx::of_job(&job, TIER).unwrap()
    }

    /// Parts in any order, twice, and with somebody else's between them. The directory has been quiet for longer than an entry may wait, and the batches that take the parts in are far apart:
    /// more slots pass between two of them than an upload has entries.
    #[test]
    fn a_name_goes_in_by_entries_of_l1() {
        let tx = tx("alice");
        let (id, entries) = upload(&tx.to_bytes()).unwrap();
        println!("{} bytes, {} entries", tx.to_bytes().len(), entries.len());
        assert!(entries.iter().all(|e| e.len() <= PAYLOAD && is_forced(e)));
        let mut d = dir();
        let empty = d.directory_root();
        let (mut place, mut slot) = (70, 1_000);
        let mut take = |d: &mut ObliviousDirectory, e: &[u8]| {
            (place, slot) = (place + 1, slot + 3 * UPLOAD_ENTRIES);
            d.take_forced(e, place, slot)
        };
        assert_eq!(take(&mut d, &entries[1]), Taken::Nothing, "a part before its manifest");
        assert_eq!(d.directory_root(), empty);
        assert_eq!(take(&mut d, &entries[0]), Taken::Kept);
        assert_ne!(d.directory_root(), empty);
        assert_eq!(take(&mut d, &entries[0]), Taken::Nothing);
        for i in (2..entries.len()).rev() {
            let mut spoilt = entries[i].clone();
            *spoilt.last_mut().unwrap() ^= 1;
            assert_eq!(take(&mut d, &spoilt), Taken::Nothing);
            let before = d.directory_root();
            assert_eq!(take(&mut d, &entries[i]), Taken::Kept);
            assert_ne!(d.directory_root(), before);
            assert_eq!(take(&mut d, &entries[i]), Taken::Nothing);
        }
        // Whoever joins now goes on from the same.
        let mut joined = ObliviousDirectory::from_bytes(&d.to_bytes().unwrap()).unwrap();
        assert_eq!(joined.directory_root(), d.directory_root());
        for d in [&mut d, &mut joined] {
            assert!(!d.uploads_over(900));
            assert_eq!(d.take_forced(&entries[1], 900, 1_002), Taken::Queued(id));
            assert_eq!((d.uploads(), d.forced_box_len()), (0, 1));
            // It is due from the slot it came in, and not from the directory's last change.
            assert!(d.preview_epoch(1_017).is_ok());
            assert!(matches!(d.preview_epoch(1_018), Err(NamingError::ForcedInclusionOverdue { enqueued_slot: 1_002, .. })));
            assert!(matches!(d.drain_forced_one(&[TIER]), Ok(ForcedDrainOutcome::Included { .. })));
            d.finalize_epoch(1_018).unwrap();
        }
        assert_eq!(joined.directory_root(), d.directory_root());
    }

    #[test]
    fn an_upload_that_is_no_transaction_or_never_whole_ends() {
        let (id, entries) = upload(&[5; 3 * PART_BYTES]).unwrap();
        let mut d = dir();
        let got: Vec<Taken> = entries.iter().zip(9..).map(|(e, place)| d.take_forced(e, place, 9)).collect();
        assert_eq!(got, [Taken::Kept, Taken::Kept, Taken::Kept, Taken::Bad(id)]);
        assert_eq!((d.uploads(), d.forced_box_len()), (0, 0));
        assert_eq!(d.take_forced(&entries[0], 9, 9), Taken::Kept);
        assert!(!d.uploads_over(9 + UPLOAD_ENTRIES) && d.drop_uploads(9 + UPLOAD_ENTRIES).is_empty());
        // The last entry that is in time, and the first that is not: no slot has passed.
        assert_eq!(d.take_forced(&entries[1], 9 + UPLOAD_ENTRIES, 9), Taken::Kept);
        let before = d.directory_root();
        assert_eq!(d.take_forced(&entries[2], 10 + UPLOAD_ENTRIES, 9), Taken::Nothing);
        assert_eq!(d.directory_root(), before);
        assert!(d.uploads_over(10 + UPLOAD_ENTRIES));
        assert_eq!(d.drop_uploads(10 + UPLOAD_ENTRIES), [id]);
        assert_eq!(d.directory_root(), dir().directory_root());
        assert!(upload(&[]).is_none() && upload(&[0; MOST_PARTS * PART_BYTES + 1]).is_none());
        for bad in [&MANIFEST[..], &[&MANIFEST[..], &[1; 31]].concat(), &[&MANIFEST[..], &[1; 32 * (MOST_PARTS + 1)]].concat(), PART, &[&PART[..], &[1; 34]].concat()] {
            assert_eq!(d.take_forced(bad, 9, 9), Taken::Nothing);
        }
    }

    /// Uploads of others do not end one, however many there are, and what is kept of them has a bound. The same bytes cut at other places are no upload.
    #[test]
    fn floods_of_manifests_end_no_upload_and_a_transaction_has_one_manifest() {
        let body = [5; 2 * PART_BYTES + 7];
        let (id, entries) = upload(&body).unwrap();
        let mut d = dir();
        assert_eq!(d.take_forced(&entries[0], 0, 0), Taken::Kept);
        let flood = |n: u64| [&MANIFEST[..], &tshake32(&[&n.to_le_bytes()])].concat();
        for place in 1..UPLOAD_ENTRIES {
            assert_eq!(d.take_forced(&flood(place), place, 0), Taken::Kept);
        }
        assert_eq!(d.uploads() as u64, UPLOAD_ENTRIES);
        assert!(d.to_bytes().unwrap().len() < UPLOAD_ENTRIES as usize * PAYLOAD);
        let got: Vec<Taken> = [2, 1, 3].map(|i| d.take_forced(&entries[i], UPLOAD_ENTRIES, 0)).into();
        assert_eq!(got, [Taken::Kept, Taken::Kept, Taken::Bad(id)]);
        // The flood goes as it came, one upload an entry.
        assert_eq!(d.drop_uploads(UPLOAD_ENTRIES + 1 + 5).len(), 5);
        assert_eq!(d.drop_uploads(2 * UPLOAD_ENTRIES).len() as u64, UPLOAD_ENTRIES - 6);
        assert_eq!(d.directory_root(), dir().directory_root());

        // The first part one byte short and the rest moved up: every part is what its manifest says, and the first is not taken.
        let cut: Vec<&[u8]> = vec![&body[..PART_BYTES - 1], &body[PART_BYTES - 1..2 * PART_BYTES - 1], &body[2 * PART_BYTES - 1..]];
        let mut manifest = MANIFEST.to_vec();
        cut.iter().zip(0u16..).for_each(|(b, i)| manifest.extend(part_digest(i, b)));
        let other = tshake32(&[UPLOAD_TAG, &manifest]);
        assert_ne!(other, id);
        assert_eq!(d.take_forced(&manifest, 0, 0), Taken::Kept);
        let part = |i: u16| [&PART[..], &other, &i.to_le_bytes(), cut[usize::from(i)]].concat();
        assert_eq!([0, 1, 2].map(|i| d.take_forced(&part(i), 1, 0)), [Taken::Nothing, Taken::Kept, Taken::Kept]);
    }
}
