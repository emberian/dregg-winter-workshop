//! The release decision of a fiat escrow, compiled from
//! dreggference/lean/Dreggference/FiatRelease.lean by build.rs, for dreggference-program on
//! Solana and for hosts. The Lean theorems `endorse64_open`, `endorse64_adds`,
//! `endorse64_monotone`, `release64_open`, `release64_majority`, `shapeOk_majority`,
//! `shape64_majority`, `released_is_final`, `cancel64_owner`, `cancel64_closed_once_endorsed` and
//! `cancel64_reclaim` state what each export admits. Every argument and result is a fixed-width word.
#![no_std]

unsafe extern "C" {
    safe fn dww_fiat_shape(seats: u8, threshold: u8) -> u8;
    safe fn dww_fiat_endorse(status: u8, seats: u8, endorsed: u8, seat: u8, sig_ok: u8) -> u8;
    safe fn dww_fiat_release(status: u8, seats: u8, threshold: u8, endorsed: u8, facts: u8) -> u8;
    safe fn dww_fiat_cancel(status: u8, endorsed: u8, owner_cancel: u8, now: u64, reclaim_after: u64) -> u8;
}

/// Status of a fiat escrow record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Status {
    Open = 0,
    Released = 1,
    Reclaimed = 2,
    /// Recorded, its escrow note not yet appended: every decision refuses it.
    Unfunded = 3,
}

impl Status {
    pub const fn from_u8(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Open),
            1 => Some(Self::Released),
            2 => Some(Self::Reclaimed),
            3 => Some(Self::Unfunded),
            _ => None,
        }
    }
}

/// One bit per statement fact the program checks against the escrow's record, in
/// `FiatRelease.allFacts` order.
pub mod fact {
    pub const SERVER: u8 = 1 << 0;
    pub const TEMPLATE: u8 = 1 << 1;
    pub const CONTEXT: u8 = 1 << 2;
    pub const NOT_BEFORE: u8 = 1 << 3;
    pub const NOT_AFTER: u8 = 1 << 4;
    pub const COMMITTEE: u8 = 1 << 5;
    pub const PQ_GROUP: u8 = 1 << 6;
    /// `FiatRelease.allFacts`.
    pub const ALL: u8 = 0x7F;
}

/// The endorsed-seat mask with `seat` added, or `None` when the endorsement is refused: the escrow
/// is not open, the signature did not check, the seat is not the committee's, or it already
/// endorsed.
pub fn endorse(status: Status, seats: u8, endorsed: u8, seat: u8, sig_ok: bool) -> Option<u8> {
    match dww_fiat_endorse(status as u8, seats, endorsed, seat, u8::from(sig_ok)) {
        0 => None,
        mask => Some(mask),
    }
}

/// Whether the program records an escrow whose committee has `seats` seats and threshold
/// `threshold`: at most four seats and a strict majority.
pub fn shape(seats: u8, threshold: u8) -> bool {
    dww_fiat_shape(seats, threshold) == 1
}

/// Whether the escrow is released now, given its committee, the endorsed seats and the statement
/// facts.
pub fn release(status: Status, seats: u8, threshold: u8, endorsed: u8, facts: u8) -> bool {
    dww_fiat_release(status as u8, seats, threshold, endorsed, facts) == 1
}

/// Whether a cancel instruction may spend the escrow note: never the maker's cancel, and a reclaim
/// only while open, unendorsed and after `reclaim_after`.
pub fn cancel(status: Status, endorsed: u8, owner_cancel: bool, now: u64, reclaim_after: u64) -> bool {
    dww_fiat_cancel(status as u8, endorsed, u8::from(owner_cancel), now, reclaim_after) == 1
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The linked C answers as the Lean evaluates (`#eval` of the same inputs).
    #[test]
    fn linked_decisions_match_the_lean_evaluation() {
        assert_eq!(endorse(Status::Open, 3, 0, 1, true), Some(2));
        assert_eq!(endorse(Status::Open, 3, 2, 1, true), None);
        assert_eq!(endorse(Status::Released, 3, 0, 1, true), None);
        assert!(release(Status::Open, 3, 2, 3, 0x7F));
        assert!(!release(Status::Open, 3, 2, 1, 0x7F));
        assert!(!release(Status::Open, 4, 2, 3, 0x7F));
        assert!(!release(Status::Open, 3, 2, 3, 0x7F & !fact::CONTEXT));
        assert!(shape(3, 2) && shape(1, 1) && shape(4, 3));
        assert!(!shape(4, 2) && !shape(5, 3) && !shape(2, 0) && !shape(0, 0));
        assert!(cancel(Status::Open, 0, false, 10, 5));
        assert!(!cancel(Status::Open, 2, false, 10, 5));
        assert!(!cancel(Status::Open, 0, true, 10, 5));
        assert_eq!(endorse(Status::Unfunded, 3, 0, 1, true), None);
        assert!(!release(Status::Unfunded, 3, 2, 3, 0x7F));
        assert!(!cancel(Status::Unfunded, 0, false, 10, 5));
    }
}
