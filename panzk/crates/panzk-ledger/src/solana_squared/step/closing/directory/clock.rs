// SPDX-License-Identifier: AGPL-3.0-or-later
//! The joint receiver of seals and clocks in slot zero, which every new network has.
//! One made before it has the seal's alone there. The account in the
//! manifest's genesis ledger pins which six shapes apply. A node may follow different ledgers in the same process.

use super::{BOUND_SHAPE_NAMES, Candidate, DirectoryWork, DirectoryWorkKind, Kind, StepError};

pub const SHAPE: &str = "directory_seal_clock";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Profile {
    Ordinary,
    SealClock,
}

impl Profile {
    pub fn shape_names(self) -> [&'static str; 6] {
        let mut names = BOUND_SHAPE_NAMES;
        if self == Self::SealClock {
            names[0] = SHAPE;
        }
        names
    }
}

impl Candidate {
    /// Record both branches in the same room, without changing the ordinary
    /// recorder's choice or changing a directory edit into a seal.
    pub fn joint_seal(mut self) -> Result<Self, StepError> {
        if self.kind != Kind::Seal {
            return Err(StepError::Refused);
        }
        self.kind = Kind::SealClock;
        Ok(self)
    }
}

// The first 216 cells of the edit child end at the receipt roster.
// No paths, signature arenas or recursive verifier block follow them.
const CLOCK_WORDS: usize = 432;
const DISPATCH: usize = 11;
const EDIT: usize = 64;
const QUEUE_HEAD: usize = 248 + 67;

impl DirectoryWork {
    /// Start from the checked general edit. Keep the same claim, place,
    /// configuration and before/after commitments. A nonempty queue needs
    /// the general receiver's authenticated oldest slot and deadline.
    pub fn prefer_direct_clock(mut self) -> Self {
        if self.kind != DirectoryWorkKind::Edit {
            return self;
        }
        let Some((_, _, child)) = &self.edit_child else { return self };
        let Some(prefix) = child.get(..CLOCK_WORDS) else { return self };
        if prefix[EDIT] != 4 || prefix[QUEUE_HEAD..QUEUE_HEAD + 2] != [0, 0] {
            return self;
        }
        self.arena = prefix.to_vec();
        self.arena[DISPATCH] = 1;
        self.kind = DirectoryWorkKind::Clock;
        self.edit_child = None;
        // The old memo is about the general receiver, never this execution.
        self.ran = Default::default();
        self
    }

    pub(super) fn check_dispatch(&self) -> Result<(), String> {
        let direct = self.kind == DirectoryWorkKind::Clock;
        if direct && self.arena.len() != CLOCK_WORDS
            || self.arena.get(DISPATCH) != Some(&u64::from(direct))
        {
            return Err("wrong directory seal/clock arena or selector".into());
        }
        Ok(())
    }
}
