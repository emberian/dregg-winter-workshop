// SPDX-License-Identifier: AGPL-3.0-or-later
//! Names under names: `@org/team/alice/pay` is the record of `@org`, the child it mounts at `team`, the child that one mounts at `alice`, and there `/pay`.
//!
//! Every record on the way is an entry of the one directory, read by its key ([`RoutedCapSlot::SubDirectoryMount`] names the child's principal and the path of its
//! record, which is all the key is made of) and checked under the directory's roots by whoever looks it up for [`walk`]. The authority begins whole and each mount
//! narrows it. What a step allows is `dregg_authmesh::word::{mount, route}`, compiled from `PanZk.Authmesh.Decision`; that a path's authority is within every mount on it,
//! and that taking a mount out ends everything under it, is `PanZk.Zkvm.DirectoryTree`. Nothing here is remembered between two walks: a mount that the parent's
//! present record does not have is not there.

use dregg_authmesh::word::{self, Route};
use dsig_sheetpan::sorted_gap_nft::Digest50;

use crate::NamingError;
use crate::living::{LivingPrincipalRecord, NameLocator, RoutedCapSlot, validate_canonical_path};
use crate::vpir::split_entry;

/// Mounts that a path may go through.
pub const MAX_HOPS: usize = 16;

/// A directory at one state, to somebody who has checked its roots: `slot` is the state's, and `row` the entry of a key (its header and its sidecar) or that there is none. `row`
/// answers with an error, and never with `None`, where it does not know.
pub struct Directory<'a> {
    pub scope: [u8; 32],
    pub slot: u64,
    pub row: &'a mut dyn FnMut(&Digest50) -> Result<Option<Vec<u8>>, NamingError>,
}

/// Where a walk begins: the key of the first record, how it is named, and the key it is sealed under.
pub struct Start<'a> {
    pub mode: u8,
    pub key: Digest50,
    pub sealed_under: &'a [u8; 32],
}

/// A record on a path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub key: Digest50,
    /// Original row in the directory. Re-seal updates at this index.
    pub slot_idx: u64,
    pub mode: u8,
    pub owner: [u8; 32],
    pub seq: u64,
    pub expiry: u64,
    pub record: LivingPrincipalRecord,
    /// What the path allows here ([`Route::right`], and the operations of an agent's port).
    pub authority: u64,
}

/// Why a path ends before its last segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// The directory has no entry there, which the gap between its neighbours shows.
    Absent,
    /// A global handle whose lease is over.
    Lapsed,
    /// The entry does not open: its owner sealed something else.
    Unreadable,
    /// The record before it mounts nothing at this segment.
    NoMount,
    /// The record is there, and the mounts before it do not let a path through to it.
    NotAllowed,
}

/// `at` is 0 for the name itself, and `n` for the record at its `n`th segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stopped {
    pub at: usize,
    pub why: End,
}

fn read(dir: &mut Directory<'_>, s: &Start<'_>) -> Result<Result<Place, End>, NamingError> {
    let Some(row) = (dir.row)(&s.key)? else { return Ok(Err(End::Absent)) };
    let (h, blob) = split_entry(&row)?;
    if h.name_key != s.key {
        return Err(NamingError::PirDecodeFailed("an entry of another name"));
    }
    if h.mode_tag == 2 && h.lease_expiry <= dir.slot {
        return Ok(Err(End::Lapsed));
    }
    let opened = if h.mode_tag == s.mode { h.open_living(blob, s.sealed_under, &dir.scope).ok() } else { None };
    Ok(opened.ok_or(End::Unreadable).map(|record| Place {
        key: s.key, slot_idx: h.slot_idx, mode: h.mode_tag, owner: h.owner_principal_commit, seq: h.record_seq, expiry: h.lease_expiry, record, authority: u64::MAX,
    }))
}

/// The records from `start` down `path`, the first one first, or where the path ends. An error is a directory that does not check, and says nothing of the name.
pub fn walk(dir: &mut Directory<'_>, start: &Start<'_>, path: &[String]) -> Result<Result<Vec<Place>, Stopped>, NamingError> {
    if path.len() > MAX_HOPS || path.iter().any(|s| s.contains('/') || validate_canonical_path(s).is_err()) {
        return Err(NamingError::InvalidCanonicalName("a path of at most 16 labels"));
    }
    let stop = |at, why| Ok(Err(Stopped { at, why }));
    let mut places = Vec::with_capacity(path.len() + 1);
    match read(dir, start)? {
        Ok(p) => places.push(p),
        Err(why) => return stop(0, why),
    }
    for (i, segment) in path.iter().enumerate() {
        let from: &Place = places.last().expect("the first one");
        let Some(m) = from.record.find_mount(segment) else { return stop(i + 1, End::NoMount) };
        // Before anything is looked up: a path that may not go on does not ask.
        if word::route(from.authority, Route::Mount, 0) == 0 {
            return stop(i + 1, End::NotAllowed);
        }
        let (key, sealed_under) = NameLocator::ScopedPublic { owner_root: m.child, path: m.path.to_owned() }.derive_zero_committee_keys()?;
        let authority = from.authority;
        match read(dir, &Start { mode: 1, key, sealed_under: &sealed_under })? {
            Ok(mut p) => {
                p.authority = word::mount(authority, m.mask, &m.child, &p.owner);
                if p.authority == 0 {
                    return stop(i + 1, End::NotAllowed);
                }
                places.push(p);
            }
            Err(why) => return stop(i + 1, why),
        }
    }
    Ok(Ok(places))
}

/// What a person writes for a slot at the end of a path. No child is mounted under one of these.
pub const SLOT_NAMES: [&str; 7] = ["pay", "custody", "agent", "guard", "sol", "account", "evm"];

/// The key of a slot by what a person writes for it: `sol` is the owner's address on Solana, and `account` the one on this ledger.
pub fn slot_key(name: &str) -> &str {
    match name {
        "sol" => "chain:501:1",
        "account" => "chain:501:2",
        n => n,
    }
}

fn kind(s: &RoutedCapSlot) -> (Route, u64) {
    match s {
        RoutedCapSlot::ShieldedPay { .. } => (Route::Pay, 0),
        RoutedCapSlot::WalletAuthority { .. } => (Route::Custody, 0),
        RoutedCapSlot::ExternalChainVoucher { .. } => (Route::Chain, 0),
        RoutedCapSlot::AgentSoonPort { ops_mask, .. } => (Route::Agent, *ops_mask),
        RoutedCapSlot::AnonymousGuardianSchedule { .. } => (Route::Guard, 0),
        RoutedCapSlot::SubDirectoryMount { .. } => (Route::Mount, 0),
    }
}

impl Place {
    /// What the path allows at a slot of this record; 0 for nothing.
    pub fn allows(&self, slot: &RoutedCapSlot) -> u64 {
        let (route, ops) = kind(slot);
        word::route(self.authority, route, ops)
    }

    /// The slot that `name` says, with what the path allows there. `None`: the record has none, or the path does not lead to it.
    pub fn slot(&self, name: &str) -> Option<(&RoutedCapSlot, u64)> {
        let slot = self.record.find_slot(slot_key(name)).filter(|s| !matches!(s, RoutedCapSlot::SubDirectoryMount { .. }))?;
        Some((slot, self.allows(slot))).filter(|(_, a)| *a != 0)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::vpir::seal_living_record;
    use std::collections::BTreeMap;

    pub(crate) const SCOPE: [u8; 32] = [7; 32];
    fn pay() -> RoutedCapSlot {
        RoutedCapSlot::ShieldedPay { address: Box::new(crate::PaymentAddress([1; dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES])), fmd_detect_tag: [2; 32], pool_home: [3; 32] }
    }
    const PORT: RoutedCapSlot = RoutedCapSlot::AgentSoonPort { agent_home: [4; 32], constraint_book_vk: [5; 50], ops_mask: 0b1100 };

    pub(crate) fn mount(segment: &str, child: u8, path: &str, mask: u64) -> RoutedCapSlot {
        RoutedCapSlot::SubDirectoryMount { segment: segment.into(), child_owner_root: [child; 32], child_path: path.into(), attenuated_ops_mask: mask }
    }

    pub(crate) fn row(owner: u8, loc: &NameLocator, slots: Vec<RoutedCapSlot>) -> (Digest50, Vec<u8>) {
        let (key, under) = loc.derive_zero_committee_keys().unwrap();
        let record = LivingPrincipalRecord { record_seq: 1, principal_pin: [owner; 32], edge_label: None, slots };
        (key, seal_living_record(&under, &SCOPE, &key, loc.mode_tag(), 0, 90, &record, [6; 24]).unwrap())
    }

    pub(crate) fn of(owner: u8, path: &str) -> NameLocator {
        NameLocator::ScopedPublic { owner_root: [owner; 32], path: path.into() }
    }

    fn go(rows: &BTreeMap<Digest50, Vec<u8>>, path: &str) -> Result<Vec<Place>, Stopped> {
        let (key, under) = of(1, "org").derive_zero_committee_keys().unwrap();
        let mut look = |k: &Digest50| Ok(rows.get(k).cloned());
        let path: Vec<String> = path.split('/').filter(|s| !s.is_empty()).map(str::to_owned).collect();
        walk(&mut Directory { scope: SCOPE, slot: 5, row: &mut look }, &Start { mode: 1, key, sealed_under: &under }, &path).unwrap()
    }

    #[test]
    fn update_slot_is_the_opened_record_index_not_the_clock_or_record_sequence() {
        let loc = of(1, "org");
        let (key, under) = loc.derive_zero_committee_keys().unwrap();
        let record = LivingPrincipalRecord { record_seq: 3, principal_pin: [1; 32], edge_label: None, slots: vec![pay()] };
        let sealed = seal_living_record(&under, &SCOPE, &key, loc.mode_tag(), 7, 90, &record, [6; 24]).unwrap();
        let opened = go(&[(key, sealed)].into(), "").unwrap();
        assert_eq!((opened[0].slot_idx, opened[0].seq, opened[0].expiry), (7, 3, 90));
        let first = go(&[row(1, &loc, vec![pay()])].into(), "").unwrap();
        assert_eq!(first[0].slot_idx, 0);
    }

    /// Payments, agents with operations 1 and 2, and mounts.
    const LET: u64 = Route::Pay.right() | Route::Agent.right() | Route::Mount.right() | 0b0110;

    #[test]
    fn a_path_has_what_every_mount_lets_through_and_ends_with_the_mount() {
        let mut rows: BTreeMap<_, _> = [
            row(1, &of(1, "org"), vec![mount("team", 2, "team", LET), mount("shut", 2, "team", Route::Pay.right())]),
            // The child asks for everything, and mounts alice under another segment than she took.
            row(2, &of(2, "team"), vec![mount("boss", 3, "alice", u64::MAX)]),
            row(3, &of(3, "alice"), vec![pay(), PORT, RoutedCapSlot::WalletAuthority { charter_home: [8; 32], charter_digest: [9; 32] }]),
        ]
        .into();
        let places = go(&rows, "team/boss").unwrap();
        let alice = &places[2];
        assert_eq!((alice.owner, alice.authority), ([3; 32], LET));
        assert_eq!(alice.slot("pay"), Some((&pay(), Route::Pay.right())));
        assert_eq!(alice.slot("agent"), Some((&PORT, 0b0100)));
        // The first mount did not let custody through. By her own name it is there.
        assert_eq!(alice.slot("custody"), None);
        assert_eq!(alice.slot("sol"), None);
        assert_eq!(go(&rows, "team/alice"), Err(Stopped { at: 2, why: End::NoMount }));
        // A mount without the right to go on: its record is reached, and nothing under it.
        assert_eq!(go(&rows, "shut").unwrap()[1].owner, [2; 32]);
        assert_eq!(go(&rows, "shut/boss"), Err(Stopped { at: 2, why: End::NotAllowed }));
        // Taken out of the first record, everything under the mount is gone.
        let (k, r) = row(1, &of(1, "org"), vec![]);
        let was = rows.insert(k, r).unwrap();
        for p in ["team", "team/boss"] {
            assert_eq!(go(&rows, p), Err(Stopped { at: 1, why: End::NoMount }));
        }
        rows.insert(k, was);
        // Alice let her record go.
        rows.remove(&of(3, "alice").derive_zero_committee_keys().unwrap().0);
        assert_eq!(go(&rows, "team/boss"), Err(Stopped { at: 2, why: End::Absent }));
    }

    #[test]
    fn a_record_of_another_principal_is_not_the_mounts_child() {
        // The entry at the child's key is the property of principal 9, which the directory account would not have let in.
        let (org, r) = row(1, &of(1, "org"), vec![mount("team", 2, "team", u64::MAX)]);
        let (key, taken) = row(9, &of(2, "team"), vec![pay()]);
        assert_eq!(go(&[(org, r), (key, taken)].into(), "team"), Err(Stopped { at: 1, why: End::NotAllowed }));
    }
}
