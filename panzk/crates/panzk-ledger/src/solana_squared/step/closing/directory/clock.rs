// SPDX-License-Identifier: AGPL-3.0-or-later
//! The joint receiver of seals and clocks in slot zero, which every new network has.
//! One made before it has the seal's alone there. The account in the
//! manifest's genesis ledger pins which six shapes apply. A node may follow different ledgers in the same process.

use super::{BOUND_SHAPE_NAMES, Candidate, DirectoryWork, DirectoryWorkKind, Kind, StepError};

pub const SHAPE: &str = "directory_seal_clock";
pub use super::receivers::{name_child_room, name_room};
pub const NAME_SHAPE: &str = "directory_name";
pub const NAME_WIDE_SHAPE: &str = "directory_name_wide";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Profile {
    Ordinary,
    SealClock,
    /// An edit too is one proof, in a room for an owner and three seats.
    Direct,
    /// The same for an owner and seven seats, which is twice the table.
    DirectWide,
}

impl Profile {
    pub const ALL: [Self; 4] = [Self::Direct, Self::DirectWide, Self::SealClock, Self::Ordinary];

    /// The key of a new directory whose names take the receipts of `threshold` seats, none of which is wasted room.
    pub fn of_threshold(threshold: u16) -> Self {
        [Self::Direct, Self::DirectWide].into_iter().find(|p| usize::from(threshold) < p.signatures()).unwrap_or(Self::SealClock)
    }

    /// The signatures that one edit may show under this key.
    pub fn signatures(self) -> usize {
        match self {
            Self::Direct => 4,
            Self::DirectWide => 8,
            Self::SealClock | Self::Ordinary => 11,
        }
    }

    /// Whether an edit is one proof.
    pub fn direct(self) -> bool {
        matches!(self, Self::Direct | Self::DirectWide)
    }

    pub fn shape_names(self) -> [&'static str; 6] {
        let mut names = BOUND_SHAPE_NAMES;
        if self != Self::Ordinary {
            names[0] = SHAPE;
        }
        match self {
            Self::Direct => names[1] = NAME_SHAPE,
            Self::DirectWide => names[1] = NAME_WIDE_SHAPE,
            Self::Ordinary | Self::SealClock => (),
        }
        names
    }

    pub(super) fn proves(self, kind: DirectoryWorkKind) -> bool {
        match kind {
            DirectoryWorkKind::Clock => self != Self::Ordinary,
            DirectoryWorkKind::Edit => !self.direct(),
            DirectoryWorkKind::Name => self.direct(),
            _ => true,
        }
    }
}

impl Candidate {
    /// Record both branches in the same room, without changing the ordinary
    /// recorder's choice or changing a directory edit into a seal.
    pub fn joint_seal(mut self) -> Result<Self, StepError> {
        if self.kind != Kind::Seal {
            return Err(StepError::Refused);
        }
        self.arena = seal_arena(&self.arena, self.after.commitment())?;
        self.kind = Kind::SealClock;
        Ok(self)
    }
}

// The first 216 cells of the edit child end at the receipt roster.
// No paths, signature arenas or recursive verifier block follow them.
const CLOCK_WORDS: usize = 432;
const SEAL_WORDS: usize = 184;
const HEADER: usize = 52;
const DISPATCH: usize = 11;
const EDIT: usize = 64;
const QUEUE_HEAD: usize = 248 + 67;

/// The heap of a seal under the joint receiver: the header, the commitment after and the old slot, and the state's preimage
/// before and after with the batch's number in it, each where a clock's heap has its own (Lean `DirectoryClock.sealM`).
fn seal_arena(arena: &[u64], after: super::Root) -> Result<Vec<u64>, StepError> {
    // The seal's circuit begins with the old and the new slot, the old and the new number, and the preimage without either.
    let [old, _, seq, next, state @ ..] = arena.get(HEADER..HEADER + 54).ok_or(StepError::Refused)? else { return Err(StepError::Refused) };
    let mut out = arena[..HEADER].to_vec();
    out.resize(SEAL_WORDS, 0);
    out[60..64].copy_from_slice(&after);
    out[65] = *old;
    for (at, n) in [(84, seq), (134, next)] {
        out[at..at + 50].copy_from_slice(state);
        // Bytes 273 to 281.
        out[at + 34] |= n << 8;
        out[at + 35] |= n >> 56;
    }
    Ok(out)
}

impl DirectoryWork {
    /// The seal's work for a key whose first shape is the joint receiver.
    pub fn joint_seal(mut self) -> Result<Self, StepError> {
        if self.kind != DirectoryWorkKind::Seal {
            return Err(StepError::Refused);
        }
        self.arena = seal_arena(&self.arena, self.after)?;
        self.ran = Default::default();
        Ok(self)
    }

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

    /// The same edit for a key that takes it as one proof (Lean `DirectoryEditDirect`): the edit child's heap, and behind it the
    /// fact that the child settles, whose cell the header's word 10 has.
    pub fn direct(mut self) -> Result<Self, String> {
        if self.kind != DirectoryWorkKind::Edit {
            return Ok(self);
        }
        let fact = self.edit_fact()?;
        let (_, _, mut arena) = self.edit_child.take().ok_or("missing directory edit child arena")?;
        if arena.len() % 2 != 0 || arena.get(10) != Some(&0) {
            return Err("malformed directory edit child arena".into());
        }
        arena[10] = (arena.len() / 2) as u64;
        arena.extend(fact);
        self.arena = arena;
        self.kind = DirectoryWorkKind::Name;
        self.ran = Default::default();
        Ok(self)
    }

    /// What the run of a leg that is one proof takes of its room, and that proof alone, for whoever records the shape.
    pub fn counts(&self, profile: Profile) -> Result<super::SemTileCounts, String> {
        Ok(super::SemTileCounts::of(&self.execute_outer_with(self.kind.kind(profile), None)?))
    }

    pub fn record(&self, profile: Profile, seed: [u8; 32]) -> Result<super::LastWireProof, String> {
        let kind = self.kind.kind(profile);
        let run = self.execute_outer_with(kind, None)?;
        super::LastWireProof::of(kind.program(), run, kind.opening(), &kind.room(), seed).map_err(|e| format!("{e:?}"))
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
