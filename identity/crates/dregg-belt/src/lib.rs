// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(any(test, feature = "std")), no_std)]
//! A one-release latch. Before an epoch releases anything, its `(epoch, message digest, retry
//! salt)` is written down; a retry after a crash replays that record, and an epoch below the
//! high-water mark is never bound again. A crash can lose an epoch but cannot release two
//! messages under one.
//!
//! [`BeltLatchState`] is the record (`no_std` + `alloc`, for the browser vault), and [`FsBeltWal`]
//! (feature `std`) the file it lives in for the keygate broker. Who may bind which epoch is the
//! caller's rule; this crate keeps what was bound.
//!
//! [`jorts_keccak`] is a hash signature whose one-time leaves are epochs of this latch, and
//! [`cut_the_hash`] the `(t, N)` quorum over one of its keys.

extern crate alloc;

use alloc::vec::Vec;
use dsig_mldsa::ct::ct_eq_bytes;
use dsig_mldsa::keccak::{Shake256, finalize_cshake256, init_cshake256};

pub mod cut_the_hash;
pub mod jorts_keccak;
#[cfg(feature = "std")]
mod locked_record;
#[cfg(feature = "std")]
mod wal;
#[cfg(feature = "std")]
pub use wal::{FsBeltWal, LedgerCheckpoint, WalError};

const STATE_MAGIC: &[u8; 8] = b"QSAGBLT1";
const TAG_STATE: &[u8] = b"QSAG.BELT.LATCH.WAL/v1";

/// Encoded length of an idle [`BeltLatchState`]:
/// `magic (8) || next_epoch (8, BE) || 0 || digest (32)`.
pub const BELT_LATCH_IDLE_BYTES: usize = 8 + 8 + 1 + 32;
/// Encoded length of a latched [`BeltLatchState`]: `magic (8) || next_epoch (8, BE) || 1 ||
/// epoch (8, BE) || msg_digest (32) || retry_salt (32) || 0 (4) || digest (32)`.
pub const BELT_LATCH_LATCHED_BYTES: usize = 8 + 8 + 1 + 8 + 32 + 32 + 4 + 32;

/// The binding of one epoch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BeltLatchRecord {
    pub epoch: u64,
    pub msg_digest: [u8; 32],
    pub retry_salt: [u8; 32],
}

/// The high-water mark and the in-flight record.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BeltLatchState {
    /// Every lower epoch is consumed, including epochs a forward jump skipped.
    pub next_epoch: u64,
    pub has_in_flight: bool,
    /// The in-flight binding; meaningful only while `has_in_flight`.
    pub record: BeltLatchRecord,
}

impl BeltLatchState {
    /// Nothing bound.
    pub const fn new_empty() -> Self {
        Self {
            next_epoch: 0,
            has_in_flight: false,
            record: BeltLatchRecord { epoch: 0, msg_digest: [0; 32], retry_salt: [0; 32] },
        }
    }

    /// `next_epoch` with nothing in flight.
    pub const fn idle_at(next_epoch: u64) -> Self {
        Self { next_epoch, ..Self::new_empty() }
    }

    /// `record` in flight, every epoch up to it consumed. `None` at the last epoch.
    pub const fn latched(record: BeltLatchRecord) -> Option<Self> {
        match record.epoch.checked_add(1) {
            Some(next_epoch) => Some(Self { next_epoch, has_in_flight: true, record }),
            None => None,
        }
    }

    /// The canonical encoding: [`BELT_LATCH_IDLE_BYTES`] or [`BELT_LATCH_LATCHED_BYTES`] long,
    /// ending in a public integrity digest (a file's authentication is [`FsBeltWal`]'s MAC, a
    /// vault's its AEAD).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(BELT_LATCH_LATCHED_BYTES);
        out.extend_from_slice(STATE_MAGIC);
        out.extend_from_slice(&self.next_epoch.to_be_bytes());
        out.push(u8::from(self.has_in_flight));
        if self.has_in_flight {
            out.extend_from_slice(&self.record.epoch.to_be_bytes());
            out.extend_from_slice(&self.record.msg_digest);
            out.extend_from_slice(&self.record.retry_salt);
            out.extend_from_slice(&[0; 4]);
        }
        let digest = state_digest(&out);
        out.extend_from_slice(&digest);
        out
    }

    /// Strict decoder: `None` for any truncation, trailing byte, digest mismatch, or in-flight
    /// epoch at or above the high-water mark.
    pub fn from_bytes(raw: &[u8]) -> Option<Self> {
        if raw.len() != BELT_LATCH_IDLE_BYTES && raw.len() != BELT_LATCH_LATCHED_BYTES {
            return None;
        }
        let (body, digest) = raw.split_at(raw.len() - 32);
        if !ct_eq_bytes(&state_digest(body), digest) || &body[..8] != STATE_MAGIC {
            return None;
        }
        let next_epoch = u64::from_be_bytes(body[8..16].try_into().ok()?);
        match (body[16], &body[17..]) {
            (0, []) => Some(Self::idle_at(next_epoch)),
            (1, rest) if rest.len() == 76 && rest[72..] == [0; 4] => {
                let record = BeltLatchRecord {
                    epoch: u64::from_be_bytes(rest[..8].try_into().ok()?),
                    msg_digest: rest[8..40].try_into().ok()?,
                    retry_salt: rest[40..72].try_into().ok()?,
                };
                (record.epoch < next_epoch).then_some(Self { next_epoch, has_in_flight: true, record })
            }
            _ => None,
        }
    }
}

fn state_digest(body: &[u8]) -> [u8; 32] {
    let mut sponge = init_cshake256(b"", TAG_STATE);
    sponge.absorb(body);
    finish(sponge)
}

fn finish(mut sponge: Shake256) -> [u8; 32] {
    finalize_cshake256(&mut sponge, true);
    let mut out = [0; 32];
    sponge.squeeze(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn latched() -> BeltLatchState {
        BeltLatchState::latched(BeltLatchRecord { epoch: 6, msg_digest: [7; 32], retry_salt: [9; 32] }).unwrap()
    }

    #[test]
    fn encoding_round_trips_and_every_corruption_is_refused() {
        assert_eq!(BeltLatchState::default(), BeltLatchState::new_empty());
        for (state, len) in [
            (BeltLatchState::new_empty(), BELT_LATCH_IDLE_BYTES),
            (BeltLatchState::idle_at(u64::MAX), BELT_LATCH_IDLE_BYTES),
            (latched(), BELT_LATCH_LATCHED_BYTES),
        ] {
            let raw = state.to_bytes();
            assert_eq!(raw.len(), len);
            assert_eq!(BeltLatchState::from_bytes(&raw), Some(state));
            if state.has_in_flight {
                // The digest qsag's `BeltLatchState` (workshop history, `4ca030912`) wrote for this state.
                let hex: String = raw[93..].iter().map(|b| format!("{b:02x}")).collect();
                assert_eq!(hex, "243b0e4f7a93410114d0e236f2001defa5e8f292a0100393841c16b2e97d338b");
            }
            for i in 0..raw.len() {
                let mut bad = raw.clone();
                bad[i] ^= 1;
                assert_eq!(BeltLatchState::from_bytes(&bad), None, "byte {i}");
                assert_eq!(BeltLatchState::from_bytes(&raw[..i]), None, "length {i}");
            }
            assert_eq!(BeltLatchState::from_bytes(&[&raw[..], &[0]].concat()), None);
        }
    }

    /// A digest is public, so a record can carry a right one and still be no state a latch writes.
    #[test]
    fn a_well_digested_impossible_state_is_refused() {
        let mut stale = latched();
        stale.next_epoch = 6;
        assert_eq!(BeltLatchState::from_bytes(&stale.to_bytes()), None);
        let last = BeltLatchRecord { epoch: u64::MAX, ..Default::default() };
        assert_eq!(BeltLatchState::latched(last), None);
    }
}
