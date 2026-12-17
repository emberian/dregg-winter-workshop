//! One pre-release image per funded R1 leaf and local cumulative tick.
//! Share one rollback-protected directory among all writers. The portal
//! orders candidates; the R1 caller checks funding, predecessor, evidence
//! and consent before committing and again on recovery.
use crate::paid_service::r1::{immutable, read};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::{anchor_powercall::AnchorPortalHost, wire::MAX_WIRE_BYTES};
use std::path::{Path, PathBuf};

type Word = [u8; 32];

fn portal() -> Result<AnchorPortalHost, String> {
    AnchorPortalHost::new(sha256(&[b"R1/group/portal/v1"]), 1, 6, false)
        .map_err(|e| format!("R1 publication portal: {e:?}"))
}

// Every attempt for this tick competes on the same predecessor, even
// when two replicas disagree on the evidence, job or current funding pin.
fn slot(leaf: Word, tick: u32) -> Result<Word, String> {
    if leaf == [0; 32] || !(1..=4).contains(&tick) {
        return Err("invalid R1 funded leaf or group tick".into());
    }
    Ok(sha256(&[b"R1/group/slot/v1", &leaf, &tick.to_le_bytes()]))
}

fn address(key: Word, bytes: &[u8]) -> Result<Word, String> {
    if bytes.is_empty() || bytes.len() > MAX_WIRE_BYTES {
        return Err("invalid R1 group image size".into());
    }
    Ok(sha256(&[b"R1/group/image/v1", &key, bytes]))
}

fn path(dir: &Path, id: Word) -> PathBuf {
    dir.join(format!("r1-group-{}", bs58::encode(id).into_string()))
}

/// Persist bytes before the decision. An interrupted or losing writer
/// can leave an unselected image. Only an exact retry can restore a
/// missing body after publication. Retry unchanged on uncertain I/O.
pub(super) fn commit(dir: &Path, leaf: Word, tick: u32, bytes: &[u8]) -> Result<Word, String> {
    let key = slot(leaf, tick)?;
    let id = address(key, bytes)?;
    let host = portal()?;
    if host
        .published_successor(dir, key)
        .map_err(|e| e.to_string())?
        .is_some_and(|winner| winner != id)
    {
        return Err("conflicting R1 group image".into());
    }
    immutable(&path(dir, id), bytes)?;
    host.publish_successor(dir, key, id)
        .map_err(|e| e.to_string())?;
    Ok(id)
}

/// Only an unoccupied slot returns None. Never scan for a fallback image.
pub(super) fn recover(dir: &Path, leaf: Word, tick: u32) -> Result<Option<Vec<u8>>, String> {
    let key = slot(leaf, tick)?;
    let Some(id) = portal()?
        .published_successor(dir, key)
        .map_err(|e| e.to_string())?
    else {
        return Ok(None);
    };
    let bytes = read(&path(dir, id), MAX_WIRE_BYTES)?;
    if address(key, &bytes)? != id {
        return Err("wrong R1 group image".into());
    }
    Ok(Some(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, sync::Barrier, thread};

    const LEAF: Word = [1; 32];

    #[test]
    fn missing_winner_never_means_vacant() {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        let bytes = vec![5; 100_000]; // A full group can exceed the 64 KiB order archive.
        let expected = address(slot(LEAF, 1).unwrap(), &bytes).unwrap();
        let file = path(d, expected);
        immutable(&file, &bytes).unwrap();
        assert_eq!(recover(d, LEAF, 1).unwrap(), None);
        commit(d, LEAF, 1, &bytes).unwrap(); // drop the acknowledgement
        fs::remove_file(&file).unwrap();
        assert!(recover(d, LEAF, 1).is_err());
        assert!(commit(d, LEAF, 1, b"replace").is_err());
        assert_eq!(commit(d, LEAF, 1, &bytes).unwrap(), expected);
        assert_eq!(recover(d, LEAF, 1).unwrap(), Some(bytes.clone()));
        fs::write(&file, b"damaged").unwrap();
        assert!(recover(d, LEAF, 1).is_err());
        assert!(commit(d, LEAF, 1, &bytes).is_err());
    }

    #[test]
    fn two_candidates_leave_one_recoverable_decision() {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        let gate = Barrier::new(2);
        let send = |byte| {
            gate.wait();
            commit(d, LEAF, 1, &[byte])
        };
        let (left, right) = thread::scope(|scope| {
            let first = scope.spawn(|| send(1));
            let second = send(2);
            (first.join().unwrap(), second)
        });
        assert_ne!(left.is_ok(), right.is_ok());
        let winner = if left.is_ok() { 1 } else { 2 };
        assert_eq!(recover(d, LEAF, 1).unwrap(), Some(vec![winner]));
        assert_eq!(
            commit(d, LEAF, 1, &[winner]).unwrap(),
            left.or(right).unwrap()
        );
        assert!(commit(d, LEAF, 1, &[3 - winner]).is_err());
        assert_eq!(recover(d, LEAF, 2).unwrap(), None);
        assert_eq!(recover(d, [2; 32], 1).unwrap(), None);
        assert!(commit(d, LEAF, 2, &[]).is_err());
        assert!(commit(d, LEAF, 0, b"x").is_err());
        assert!(commit(d, LEAF, 5, b"x").is_err());
        assert!(recover(d, [0; 32], 1).is_err());
    }

    #[test]
    fn a_genuine_image_under_another_tick_is_refused() {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        let first = commit(d, LEAF, 1, b"one").unwrap();
        portal()
            .unwrap()
            .publish_successor(d, slot(LEAF, 2).unwrap(), first)
            .unwrap();
        assert!(recover(d, LEAF, 2).is_err());
        assert!(commit(d, LEAF, 2, b"one").is_err());
        assert_eq!(recover(d, LEAF, 1).unwrap(), Some(b"one".to_vec()));
    }
}
