// SPDX-License-Identifier: AGPL-3.0-or-later
//! The end of a committee member's epoch.
//!
//! All that a member keeps secret for an epoch, the key of its votes and the seeds of its tickets and of slot encryption, is made of one seed in one file. A committee hands
//! a vault over to the next by a quorum's signatures of the next one's entry ([`Handoff`]). A member gives its signature by [`close`] alone, and in this order: the entry it
//! signs is durable ([`Records`]); the seed is written over and gone; it signs. So of the members whose signatures made the hand-over, none that kept to this can vote, or open
//! an order, of the epoch that is over: whoever takes their machines afterwards finds nothing. A stop anywhere on the way leaves either the seed and no promise, or a
//! promise that the next [`Closed::open`] finishes.
//!
//! A member signs one entry an epoch. It signs none while L1 may still settle a batch that it signed the header of: then the entry would name another last batch than L1 has,
//! and the committee would be gone with nobody after it.
//!
//! The Ed25519 key by which L1 and the roster know the member stays: it is not of an epoch.

/// The proof vault installs successors by settlement. The legacy signed entry below is a separate protocol.
#[path = "custody_epoch.rs"]
pub mod custody;

use std::path::Path;

use dsig_solana_wire::bridge_vault::{HANDOFF_BYTES, HANDOFF_TAG, Handoff};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};

use crate::config::{NetworkManifest, RoleConfig, load_ed25519_signing_key};
use crate::durable::{Records, forget};
use crate::l1::L1VaultSnapshot;
use crate::wal::{ReplayState, Wal};

pub fn entry(b: &[u8]) -> Option<Handoff> {
    let b: &[u8; HANDOFF_BYTES] = b.try_into().ok()?;
    let rest = b.strip_prefix(HANDOFF_TAG)?;
    Some(Handoff::from_body(rest[..32].try_into().expect("32 bytes"), rest[32..].try_into().expect("its length")))
}

/// The epochs of one member that are over.
pub struct Closed(Records);

fn why(e: std::io::Error) -> String {
    format!("the end of an epoch: {e}")
}

/// Round grants are private material of the same generation as the master.
/// Erase them first so that a surviving master always triggers recovery.
pub(crate) fn forget_generation(seed: &Path) -> std::io::Result<()> {
    for suffix in ["rounds", "slots"] {
        let path = seed.with_added_extension(suffix);
        match std::fs::symlink_metadata(&path) {
            Ok(m) if m.is_file() => forget(&path)?,
            Ok(_) => return Err(std::io::Error::other(format!("{suffix} must be a regular file"))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
    }
    forget(seed)
}

impl Closed {
    /// The records in the directory of a node, whose log is held.
    pub fn open(dir: &Path) -> Result<Self, String> {
        Records::open(&dir.join("closed")).map(Closed).map_err(why)
    }

    fn name(now: &Handoff) -> String {
        Self::named(&now.instance, now.epoch)
    }

    fn named(instance: &[u8; 32], epoch: u64) -> String {
        format!("{}-{epoch}", hex::encode(instance))
    }

    /// The entry that the member closed the epoch of `now` with. What a stop left of the epoch's `seed` is gone after this.
    pub fn next(&self, now: &Handoff, seed: Option<&Path>) -> Result<Option<Handoff>, String> {
        let Some(b) = self.0.get(&Self::name(now)).map_err(why)? else { return Ok(None) };
        seed.map_or(Ok(()), forget_generation).map_err(why)?;
        entry(&b).map(Some).ok_or_else(|| "the end of an epoch: not an entry".into())
    }

    /// The epoch of `now` is over, and `next` is what came after it. Its seed is gone when this returns.
    pub fn close(&mut self, now: &Handoff, next: &Handoff, seed: Option<&Path>) -> Result<(), String> {
        match self.next(now, seed)? {
            Some(was) if was == *next => Ok(()),
            Some(_) => Err("this member has closed the epoch with another committee's entry".into()),
            None => {
                self.0.put(&Self::name(now), &next.to_bytes()).map_err(why)?;
                seed.map_or(Ok(()), forget_generation).map_err(why)
            }
        }
    }
}

/// Whether a member whose own directory is `dir` still needs the seed that its configuration names: that of the first epoch, whose roster is `first`. It needs none once it has given its word that this epoch
/// is over, or knows the entry after it by a quorum's signatures. It only looks, so the node may be running.
pub fn needs_seed(dir: &Path, first: &Handoff) -> bool {
    !is_closed(dir, &first.instance, first.epoch) && !crate::terms::has_steps(&dir.join(crate::terms::DIR))
}

/// Whether the member whose own directory is `dir` has given its word that `epoch` of the vault `instance` is over. It only looks.
pub fn is_closed(dir: &Path, instance: &[u8; 32], epoch: u64) -> bool {
    dir.join("closed").join(Closed::named(instance, epoch)).exists()
}

/// What a vault on L1 has: its committee, how many batches have settled, and which ([`dsig_solana_wire::bridge_vault::trail`]).
#[derive(Clone, Copy)]
pub(crate) struct Above {
    pub(crate) roster: Handoff,
    pub(crate) seq: u64,
    pub(crate) trail: [u8; 32],
}

/// Whether a member that said `said` may sign that `next` comes after `now`.
fn may_close(now: &Handoff, next: &Handoff, l1: &Above, said: &ReplayState) -> Result<(), String> {
    if l1.roster != *now {
        return Err("L1 has another committee than this member's".into());
    }
    if !now.followed_by(&HostKeccak256, next, &l1.trail) {
        return Err("not an entry that L1 would take after its last settled batch".into());
    }
    match said.committee_header_sigs.last_key_value() {
        Some((seq, _)) if *seq >= l1.seq => Err(format!("this member signed the header of batch {seq}, which L1 may still settle: hand over when it has")),
        _ => Ok(()),
    }
}

/// End the epoch of the member of `cfg`, whose node is down, and sign that `next` comes after it. Asked again it signs the same again.
pub fn close(cfg: &RoleConfig, m: &NetworkManifest, next: &Handoff, l1: &L1VaultSnapshot) -> Result<[u8; 64], String> {
    // Who holds the log is the only one that speaks for the member.
    let (_wal, records) = Wal::open(&cfg.wal_dir).map_err(|e| e.to_string())?;
    let (now, seed) = (m.handoff()?, cfg.member_master_seed_file.as_deref().ok_or("not a member of a committee: no member_master_seed_file")?);
    let key = load_ed25519_signing_key(cfg.secret_key_file.as_ref().ok_or("this role needs secret_key_file")?)?;
    let l1 = Above { roster: l1.roster.to_handoff()?, seq: l1.seq, trail: l1.trail };
    let mut closed = Closed::open(&cfg.wal_dir)?;
    prepare(&mut closed, &now, next, &l1, &ReplayState::from_records(&records), seed)?;
    if m.slot_keys.is_some() {
        crate::slots::windows::Secrets::open(&cfg.wal_dir, 0)?.close()?;
    }
    Ok(key.sign(&next.to_bytes()).to_bytes())
}

#[cfg(test)]
pub(crate) fn sign(closed: &mut Closed, now: &Handoff, next: &Handoff, l1: &Above, said: &ReplayState, seed: &Path, key: &SigningKey) -> Result<[u8; 64], String> {
    prepare(closed, now, next, l1, said, seed)?;
    Ok(key.sign(&next.to_bytes()).to_bytes())
}

/// The running member drops its remaining in-memory keys between this and signing.
pub(crate) fn prepare(closed: &mut Closed, now: &Handoff, next: &Handoff, l1: &Above, said: &ReplayState, seed: &Path) -> Result<(), String> {
    if closed.next(now, Some(seed))?.is_none() {
        may_close(now, next, l1, said)?;
    }
    closed.close(now, next, Some(seed))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::durable::Step;
    use crate::wal::WalRecord;
    use dsig_solana_wire::bridge_vault::HEADER_BYTES;

    fn now() -> Handoff {
        Handoff { instance: [7; 32], epoch: 4, prev_entry: [1; 32], prev_closing_batch: [2; 32], members_root: [3; 32], committee_size: 4, fault_bound: 1, quorum: 3 }
    }

    fn after(now: &Handoff, members: u8, closing: [u8; 32]) -> Handoff {
        Handoff { epoch: now.epoch + 1, prev_entry: now.digest(&HostKeccak256), prev_closing_batch: closing, members_root: [members; 32], ..*now }
    }

    fn vault(roster: &Handoff, seq: u64, trail: [u8; 32]) -> Above {
        Above { roster: *roster, seq, trail }
    }

    fn signed(upto: u64) -> ReplayState {
        ReplayState::from_records(&(0..upto).map(|seq| WalRecord::CommitteeHeaderSig { seq, header_bytes: [0; HEADER_BYTES], signature: [0; 64], after_signature: [0; 64] }).collect::<Vec<_>>())
    }

    /// Wherever the machine stops: no signature of the next entry is out while the seed is there, one entry has the member's signature, and it can be had again.
    #[test]
    fn no_signature_while_the_seed_is_there() {
        let key = SigningKey::from_bytes(&[5; 32]);
        let (now, l1) = (now(), vault(&now(), 6, [9; 32]));
        let (next, other) = (after(&now, 8, [9; 32]), after(&now, 6, [9; 32]));
        for step in Step::ALL {
            let dir = tempfile::tempdir().unwrap();
            let seed = dir.path().join("master.key");
            std::fs::write(&seed, [0x5E; 65]).unwrap();
            // Another name of the file shows what became of its bytes.
            let bytes = dir.path().join("bytes");
            std::fs::hard_link(&seed, &bytes).unwrap();
            let grants = seed.with_added_extension("rounds");
            let pads = dir.path().join("pads");
            std::fs::write(&grants, [0x25; 128]).unwrap();
            std::fs::hard_link(&grants, &pads).unwrap();
            let gone = || !seed.exists() && std::fs::read(&bytes).unwrap() == [0; 65]
                && !grants.exists() && std::fs::read(&pads).unwrap() == [0; 128];
            let mut c = Closed::open(dir.path()).unwrap();
            c.0.stop_after(step);
            assert!(sign(&mut c, &now, &next, &l1, &signed(6), &seed, &key).is_err());
            assert!(!gone(), "it stopped before");
            drop(c);
            let mut c = Closed::open(dir.path()).unwrap();
            let promised = c.next(&now, Some(&seed)).unwrap();
            let was = ![Step::Written, Step::Linked].contains(&step);
            assert_eq!((promised.is_some(), gone()), (was, was), "{step:?}");
            // It may still give its word to another only where it gave none.
            let to_other = sign(&mut c, &now, &other, &l1, &signed(6), &seed, &key);
            assert_eq!(to_other.is_ok(), promised.is_none(), "{step:?}");
            assert!(gone());
            let to_next = sign(&mut c, &now, &next, &l1, &signed(6), &seed, &key);
            assert!(to_next.is_ok() != to_other.is_ok());
            // And again, also when L1 has gone on.
            let kept = if to_next.is_ok() { next } else { other };
            let again = sign(&mut c, &now, &kept, &vault(&kept, 7, [4; 32]), &signed(6), &seed, &key).unwrap();
            assert_eq!(Ok(again), to_next.or(to_other));
            assert!(panzk_zkvm::solana_squared::operator::signed_by(&key.verifying_key().to_bytes(), &kept.to_bytes(), &again));
        }
    }

    #[test]
    fn a_member_waits_for_what_it_signed() {
        let (now, key) = (now(), SigningKey::from_bytes(&[5; 32]));
        let dir = tempfile::tempdir().unwrap();
        let seed = dir.path().join("master.key");
        std::fs::write(&seed, [0x5E; 65]).unwrap();
        let mut c = Closed::open(dir.path()).unwrap();
        let next = after(&now, 8, [9; 32]);
        let mut refused = |next: &Handoff, l1: &Above, upto| sign(&mut c, &now, next, l1, &signed(upto), &seed, &key).unwrap_err();
        assert!(refused(&next, &vault(&now, 6, [9; 32]), 7).contains("batch 6"), "L1 may still settle batch 6");
        assert!(refused(&next, &vault(&now, 7, [8; 32]), 7).contains("not an entry"), "L1 has settled another batch since");
        assert!(refused(&Handoff { quorum: 2, ..next }, &vault(&now, 6, [9; 32]), 6).contains("not an entry"));
        assert!(refused(&next, &vault(&next, 6, [9; 32]), 6).contains("another committee"));
        assert!(seed.exists());
        sign(&mut c, &now, &next, &vault(&now, 6, [9; 32]), &signed(6), &seed, &key).unwrap();
        assert!(!seed.exists() && entry(&next.to_bytes()) == Some(next) && entry(&next.to_bytes()[1..]).is_none());
        // The epoch after is another one.
        assert!(c.next(&next, None).unwrap().is_none());
    }

    /// Handover closes cleanly across committee growth (`4 -> 7 -> 28`, crossing the 27-seat QAx
    /// boundary) and shrink (`7 -> 5`), erasing the outgoing seed before any signature leaves the node.
    #[test]
    fn handover_grows_across_qax_boundary_and_shrinks_safely() {
        let key = SigningKey::from_bytes(&[9; 32]);
        let transitions = [
            ((4u32, 1u32, 3u32), (7u32, 2u32, 5u32)),
            ((7, 2, 5), (28, 9, 19)),
            ((7, 2, 5), (5, 1, 4)),
        ];
        for (idx, ((n0, f0, q0), (n1, f1, q1))) in transitions.into_iter().enumerate() {
            let dir = tempfile::tempdir().unwrap();
            let seed = dir.path().join("master.key");
            std::fs::write(&seed, [0x44; 65]).unwrap();
            let mut c = Closed::open(dir.path()).unwrap();
            let cur = Handoff {
                instance: [7; 32], epoch: idx as u64, prev_entry: [1; 32], prev_closing_batch: [2; 32],
                members_root: [3; 32], committee_size: n0, fault_bound: f0, quorum: q0,
            };
            let closing = [0xA0 + idx as u8; 32];
            let next = Handoff {
                epoch: cur.epoch + 1,
                prev_entry: cur.digest(&HostKeccak256),
                prev_closing_batch: closing,
                members_root: [0x55 + idx as u8; 32],
                committee_size: n1,
                fault_bound: f1,
                quorum: q1,
                ..cur
            };
            // Unsound resized entry is refused without erasing the seed.
            let bad = Handoff { quorum: f1, ..next };
            assert!(sign(&mut c, &cur, &bad, &vault(&cur, 6, closing), &signed(6), &seed, &key).is_err());
            assert!(seed.exists());
            let sig = sign(&mut c, &cur, &next, &vault(&cur, 6, closing), &signed(6), &seed, &key).unwrap();
            assert!(!seed.exists());
            assert!(panzk_zkvm::solana_squared::operator::signed_by(&key.verifying_key().to_bytes(), &next.to_bytes(), &sig));
            assert_eq!(c.next(&cur, None).unwrap(), Some(next));
        }
    }
}
