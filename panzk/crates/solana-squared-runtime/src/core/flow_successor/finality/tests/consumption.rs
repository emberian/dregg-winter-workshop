// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local exclusion for one enrolled parent in the paid fixture. This
//! directory must be unique and retained. Copying or rolling back the
//! directory defeats local exclusion. It is never a bridge authorization.

use super::{Hash, Installation, Pin, Policy, why};
use super::super::super::authorization::parent_statement;
use crate::durable::Records;
use std::{fs, path::Path};

const DIRECTORY: &str = "flow-parent";
const NAME: &str = "use";
pub(super) const CONSUMED: &str = "Flow parent already consumed";

/// Enrollment precedes the choice of successor. The installation scope
/// includes the ordered owner-to-Step map as well as the stake weights.
pub(super) fn enrolled(policy: &Policy, pin: &Pin, installed: &Installation) -> Result<Hash, String> {
    let scope = installed.scope().ok_or("missing Flow installation scope")?;
    let mut h = parent_statement("solana-squared/local-flow-parent/v1", policy, pin);
    h.update(dsig_solana_wire::claim_run::bytes(&scope));
    Ok(h.finalize().into())
}

// There is one record for the whole parent, never one file per proposal.
// The initial 32 bytes are replaced by those bytes plus the checked use.
pub(super) fn provision(root: &Path, parent: Hash) -> Result<(), String> {
    let dir = root.join(DIRECTORY);
    fs::create_dir(&dir).map_err(why)?;
    Records::open(&dir).map_err(why)?.put(NAME, &parent).map_err(why)
}

fn read(root: &Path) -> Result<(Records, Vec<u8>), String> {
    let dir = root.join(DIRECTORY);
    if !dir.is_dir() { return Err("missing Flow enrollment directory".into()); }
    let records = Records::open(&dir).map_err(why)?;
    let raw = records.get(NAME).map_err(why)?.ok_or("missing Flow parent record")?;
    Ok((records, raw))
}

pub(super) struct Unused {
    records: Records,
    parent: Hash,
}

impl Unused {
    // Hold the directory lock from this comparison through the local
    // checks and durable replacement. Opening never bootstraps an empty store.
    pub(super) fn open(root: &Path, parent: Hash) -> Result<Self, String> {
        let (records, raw) = read(root)?;
        if raw.len() == 64 && raw.starts_with(&parent) { return Err(CONSUMED.into()); }
        if raw != parent { return Err("different or malformed Flow parent record".into()); }
        Ok(Self { records, parent })
    }

    // An error may mean that the replacement is already durable. Consume
    // this handle in either case. No operator bundle escapes on error.
    pub(super) fn commit(mut self, receipt: Hash) -> Result<(), String> {
        self.records.put(NAME, &[self.parent, receipt].concat()).map_err(why)
    }
}

pub(super) fn recorded(root: &Path, parent: Hash, receipt: Hash) -> Result<(), String> {
    let (_, raw) = read(root)?;
    if raw != [parent, receipt].concat() { return Err("no matching local Flow consumption".into()); }
    Ok(())
}

#[test]
fn interrupted_use_requires_reopen_and_never_reuses_a_committed_parent() -> Result<(), String> {
    use crate::durable::Step;
    let (parent, chosen, other) = ([1; 32], [2; 32], [3; 32]);
    for step in Step::ALL {
        let dir = tempfile::tempdir().map_err(why)?;
        let root = dir.path();
        assert!(Unused::open(root, parent).is_err());
        provision(root, parent)?;
        assert!(provision(root, parent).is_err());
        assert!(Unused::open(root, other).is_err());
        let mut pending = Unused::open(root, parent)?;
        assert!(Unused::open(root, parent).is_err());
        pending.records.stop_after(step);
        assert!(pending.commit(chosen).is_err());
        // The injected stop leaves the host filesystem running, so a
        // rename is visible here even before the directory sync.
        if matches!(step, Step::Written | Step::Linked) {
            assert!(recorded(root, parent, chosen).is_err());
            Unused::open(root, parent)?.commit(chosen)?;
        }
        recorded(root, parent, chosen)?;
        assert!(recorded(root, parent, other).is_err());
        assert!(recorded(root, other, chosen).is_err());
        assert_eq!(Unused::open(root, parent).err().as_deref(), Some(CONSUMED));
        let live = root.join(DIRECTORY).join(NAME);
        fs::rename(live, root.join("saved")).map_err(why)?;
        assert!(Unused::open(root, parent).is_err());
        assert!(provision(root, parent).is_err());
    }
    Ok(())
}
