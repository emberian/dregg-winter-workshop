// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private network can use a joint seal/clock receiver in slot zero.
//! Pin one six-shape key for the lifetime of the process, before any
//! descriptor cache, genesis, or proving worker sees the directory.

use super::{BOUND_SHAPE_NAMES, DirectoryWork, DirectoryWorkKind, OnceLock};

pub const SHAPE: &str = "directory_seal_clock";
static SELECTED: OnceLock<bool> = OnceLock::new();

/// Opt in before loading the network. A peer or a serialized work item
/// cannot select this key. Existing networks continue to use directory_seal.
pub fn select_seal_clock() -> Result<(), &'static str> {
    if *SELECTED.get_or_init(|| true) {
        Ok(())
    } else {
        Err("the ordinary directory key is already in use")
    }
}

pub fn enabled() -> bool {
    *SELECTED.get_or_init(|| false)
}

pub fn bound_shape_names() -> [&'static str; 6] {
    let mut names = BOUND_SHAPE_NAMES;
    if enabled() {
        names[0] = SHAPE;
    }
    names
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
        if self.kind != DirectoryWorkKind::Edit || !enabled() {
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
        if direct && (!enabled() || self.arena.len() != CLOCK_WORDS)
            || self.arena.get(DISPATCH) != Some(&u64::from(direct))
        {
            return Err("wrong directory seal/clock arena or selector".into());
        }
        Ok(())
    }
}
