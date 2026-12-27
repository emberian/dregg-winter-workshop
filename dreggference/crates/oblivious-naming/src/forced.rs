// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registrations that L1 orders, for whom no sequencer takes in.
//!
//! An entry of L1's queue holds [`PAYLOAD`] bytes and a transaction of a name has a hundred thousand, so it goes in as several entries. The first is the **manifest**, the digests of all parts; its own
//! digest is what the upload goes by. Each **part** says of which upload it is and at which place. A part that is not what the manifest says is nothing, whoever sent it, so nobody can spoil
//! an upload that is not theirs, and anybody may send what is missing. Parts come in any order, but after their manifest. Every part but the last is full, so a transaction has one manifest
//! and an upload's name says which transaction it is.
//!
//! When the last part is there the transaction is whole, and the batch that took the part in runs it before any action of its own.
//!
//! **An upload's time is counted in entries of L1's queue.** One that is not whole when [`UPLOAD_ENTRIES`] more entries have been taken in after its manifest is dropped. Slots of the ledger
//! do not count: whoever makes the batches says how many entries a slot takes in, and L1 asks only that the queue moves, so by slots an upload's time could be let run out while its parts wait on
//! L1. By entries, an upload ends early only where that many entries of others are between its manifest and its last part in L1's own order.

use super::*;
use crate::wire::Reader;

/// Bytes of an entry of L1's queue, at most.
pub const PAYLOAD: usize = 2_560;
/// Parts of an upload, at most: a transaction of [`MAX_TX_BYTES`](crate::MAX_TX_BYTES) has more, and one of a name has fewer.
pub const MOST_PARTS: usize = 64;
/// Entries of L1's queue after a manifest among which its parts have to be. Whoever would keep an upload from its end has to put this many entries of their own among its parts, in the order
/// that L1 gives them. No more manifests than this are under way at once, and what is kept of uploads is five megabytes at most.
pub const UPLOAD_ENTRIES: u64 = 2_048;
const MANIFEST: &[u8; 8] = b"DRGNFRM1";
const PART: &[u8; 8] = b"DRGNFRP1";
const PART_HEAD: usize = 8 + 32 + 2;
/// Bytes of the transaction in a part.
pub const PART_BYTES: usize = PAYLOAD - PART_HEAD;

const UPLOAD_TAG: &[u8] = b"DRGNAME/UPLOAD/v1";
const PART_TAG: &[u8] = b"DRGNAME/UPLOAD-PART/v1";

type Id = [u8; 32];

/// An upload that is not whole.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Upload {
    id: Id,
    /// The place of its manifest in L1's queue.
    since: u64,
    digests: Vec<Id>,
    parts: Vec<Option<Vec<u8>>>,
}

/// What an entry of L1's queue was to the directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Taken {
    /// It is no part of an upload that is under way, or is there already.
    Nothing,
    /// The upload goes on.
    Kept,
    /// The upload is whole, and this is its transaction.
    Whole(Id, Vec<u8>),
}

/// Whether an entry of L1's queue is for the directory.
pub fn is_forced(payload: &[u8]) -> bool {
    payload.starts_with(MANIFEST) || payload.starts_with(PART)
}

fn part_digest(place: u16, body: &[u8]) -> Id {
    tshake32(&[PART_TAG, &place.to_le_bytes(), body])
}

/// The entries by which the transaction `tx` goes in, the manifest first, and what the upload goes by. `None` for one with too many parts.
pub fn upload(tx: &[u8]) -> Option<(Id, Vec<Vec<u8>>)> {
    let bodies: Vec<&[u8]> = tx.chunks(PART_BYTES).collect();
    if bodies.is_empty() || bodies.len() > MOST_PARTS {
        return None;
    }
    let mut manifest = MANIFEST.to_vec();
    bodies.iter().zip(0u16..).for_each(|(b, i)| manifest.extend(part_digest(i, b)));
    let id = tshake32(&[UPLOAD_TAG, &manifest]);
    let part = |(b, i): (&&[u8], u16)| [&PART[..], &id, &i.to_le_bytes(), b].concat();
    let parts: Vec<_> = bodies.iter().zip(0u16..).map(part).collect();
    Some((id, [vec![manifest], parts].concat()))
}

impl Upload {
    fn begin(manifest: &[u8], since: u64) -> Option<Self> {
        let (digests, []) = manifest.strip_prefix(MANIFEST)?.as_chunks::<32>() else { return None };
        (1..=MOST_PARTS).contains(&digests.len()).then(|| Upload { id: tshake32(&[UPLOAD_TAG, manifest]), since, digests: digests.to_vec(), parts: vec![None; digests.len()] })
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.since.to_le_bytes());
        out.extend((self.digests.len() as u32).to_le_bytes());
        self.digests.iter().for_each(|d| out.extend(d));
        for p in &self.parts {
            let p = p.as_deref().unwrap_or_default();
            out.extend((p.len() as u32).to_le_bytes());
            out.extend(p);
        }
    }

    fn read(r: &mut Reader<'_>) -> Option<Self> {
        let (since, n) = (r.u64()?, r.u32()? as usize);
        if n > MOST_PARTS {
            return None;
        }
        let mut u = Self::begin(&[MANIFEST, r.take(32 * n)?].concat(), since)?;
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

/// The uploads that are under way, by the places of their manifests.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Uploads(Vec<Upload>);

impl Uploads {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Take in the entry at `place` of L1's queue.
    pub fn take(&mut self, payload: &[u8], place: u64) -> Taken {
        if payload.len() > PAYLOAD {
            return Taken::Nothing;
        }
        if let Some(u) = Upload::begin(payload, place) {
            if self.0.iter().any(|x| x.id == u.id) {
                return Taken::Nothing;
            }
            self.0.push(u);
            return Taken::Kept;
        }
        let Some((head, body)) = payload.split_at_checked(PART_HEAD).filter(|(h, b)| h.starts_with(PART) && !b.is_empty()) else { return Taken::Nothing };
        let part = u16::from_le_bytes([head[40], head[41]]);
        let Some(at) = self.0.iter().position(|u| u.id[..] == head[8..40]) else { return Taken::Nothing };
        let u = &mut self.0[at];
        let i = usize::from(part);
        // A part that is short and not the last would be of another manifest for the same transaction.
        let whole = body.len() == PART_BYTES || i + 1 == u.digests.len();
        if u.over(place) || !whole || u.digests.get(i) != Some(&part_digest(part, body)) || u.parts[i].is_some() {
            return Taken::Nothing;
        }
        u.parts[i] = Some(body.to_vec());
        if u.parts.iter().any(Option::is_none) {
            return Taken::Kept;
        }
        let u = self.0.remove(at);
        Taken::Whole(u.id, u.parts.into_iter().flatten().flatten().collect())
    }

    /// Whether an upload has run out of entries where the next of L1's queue is the one at `place`.
    pub fn over(&self, place: u64) -> bool {
        self.0.iter().any(|u| u.over(place))
    }

    /// Drop those that have, and say which.
    pub fn drop_over(&mut self, place: u64) -> Vec<Id> {
        self.0.extract_if(.., |u| u.over(place)).map(|u| u.id).collect()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = (self.0.len() as u32).to_le_bytes().to_vec();
        self.0.iter().for_each(|u| u.write(&mut out));
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let all = (0..r.u32()?).map(|_| Upload::read(&mut r)).collect::<Option<_>>()?;
        r.0.is_empty().then_some(Uploads(all))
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

    /// Parts in any order, twice, spoilt, and before their manifest. Whoever joins in the middle goes on from the same.
    #[test]
    fn a_transaction_goes_in_by_entries_of_l1() {
        let tx: Vec<u8> = (0..5 * PART_BYTES + 9).map(|i| (i % 251) as u8).collect();
        let (id, entries) = upload(&tx).unwrap();
        assert!(entries.iter().all(|e| e.len() <= PAYLOAD && is_forced(e)));
        let mut u = Uploads::default();
        let mut place = 70;
        let mut take = |u: &mut Uploads, e: &[u8]| {
            place += 1;
            u.take(e, place)
        };
        assert_eq!(take(&mut u, &entries[1]), Taken::Nothing, "a part before its manifest");
        assert!(u.is_empty());
        assert_eq!(take(&mut u, &entries[0]), Taken::Kept);
        assert_eq!(take(&mut u, &entries[0]), Taken::Nothing);
        for i in (2..entries.len()).rev() {
            let mut spoilt = entries[i].clone();
            *spoilt.last_mut().unwrap() ^= 1;
            assert_eq!(take(&mut u, &spoilt), Taken::Nothing);
            let before = u.clone();
            assert_eq!(take(&mut u, &entries[i]), Taken::Kept);
            assert_ne!(u, before);
            assert_eq!(take(&mut u, &entries[i]), Taken::Nothing);
        }
        let mut joined = Uploads::from_bytes(&u.to_bytes()).unwrap();
        assert_eq!(joined, u);
        for u in [&mut u, &mut joined] {
            assert_eq!(u.take(&entries[1], 900), Taken::Whole(id, tx.clone()));
            assert!(u.is_empty());
        }
        let mut cut = joined.to_bytes();
        cut.push(0);
        assert!(Uploads::from_bytes(&cut).is_none());
    }

    #[test]
    fn an_upload_that_is_never_whole_ends() {
        let (id, entries) = upload(&[5; 3 * PART_BYTES]).unwrap();
        let mut u = Uploads::default();
        assert_eq!(u.take(&entries[0], 9), Taken::Kept);
        assert!(!u.over(9 + UPLOAD_ENTRIES) && u.drop_over(9 + UPLOAD_ENTRIES).is_empty());
        // The last entry that is in time, and the first that is not.
        assert_eq!(u.take(&entries[1], 9 + UPLOAD_ENTRIES), Taken::Kept);
        assert_eq!(u.take(&entries[2], 10 + UPLOAD_ENTRIES), Taken::Nothing);
        assert!(u.over(10 + UPLOAD_ENTRIES));
        assert_eq!(u.drop_over(10 + UPLOAD_ENTRIES), [id]);
        assert!(u.is_empty());
        assert!(upload(&[]).is_none() && upload(&[0; MOST_PARTS * PART_BYTES + 1]).is_none());
        for bad in [&MANIFEST[..], &[&MANIFEST[..], &[1; 31]].concat(), &[&MANIFEST[..], &[1; 32 * (MOST_PARTS + 1)]].concat(), PART, &[&PART[..], &[1; 34]].concat()] {
            assert_eq!(u.take(bad, 9), Taken::Nothing);
        }
    }

    /// Uploads of others do not end one, however many there are, and what is kept of them has a bound. The same bytes cut at other places are no upload.
    #[test]
    fn floods_of_manifests_end_no_upload_and_a_transaction_has_one_manifest() {
        let body = [5; 2 * PART_BYTES + 7];
        let (id, entries) = upload(&body).unwrap();
        let mut u = Uploads::default();
        assert_eq!(u.take(&entries[0], 0), Taken::Kept);
        let flood = |n: u64| [&MANIFEST[..], &tshake32(&[&n.to_le_bytes()])].concat();
        for place in 1..UPLOAD_ENTRIES {
            assert_eq!(u.take(&flood(place), place), Taken::Kept);
        }
        assert_eq!(u.len() as u64, UPLOAD_ENTRIES);
        assert!(u.to_bytes().len() < UPLOAD_ENTRIES as usize * PAYLOAD);
        let got: Vec<Taken> = [2, 1, 3].map(|i| u.take(&entries[i], UPLOAD_ENTRIES)).into();
        assert_eq!(got, [Taken::Kept, Taken::Kept, Taken::Whole(id, body.to_vec())]);
        // The flood goes as it came, one upload an entry.
        assert_eq!(u.drop_over(UPLOAD_ENTRIES + 1 + 5).len(), 5);
        assert_eq!(u.drop_over(2 * UPLOAD_ENTRIES).len() as u64, UPLOAD_ENTRIES - 6);
        assert!(u.is_empty());

        // The first part one byte short and the rest moved up: every part is what its manifest says, and the first is not taken.
        let cut: Vec<&[u8]> = vec![&body[..PART_BYTES - 1], &body[PART_BYTES - 1..2 * PART_BYTES - 1], &body[2 * PART_BYTES - 1..]];
        let mut manifest = MANIFEST.to_vec();
        cut.iter().zip(0u16..).for_each(|(b, i)| manifest.extend(part_digest(i, b)));
        let other = tshake32(&[UPLOAD_TAG, &manifest]);
        assert_ne!(other, id);
        assert_eq!(u.take(&manifest, 0), Taken::Kept);
        let part = |i: u16| [&PART[..], &other, &i.to_le_bytes(), cut[usize::from(i)]].concat();
        assert_eq!([0, 1, 2].map(|i| u.take(&part(i), 1)), [Taken::Nothing, Taken::Kept, Taken::Kept]);
    }
}
