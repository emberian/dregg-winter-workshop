// SPDX-License-Identifier: AGPL-3.0-or-later
//! One partition note. The proof uses units of the leg, the receipt uses lamports.
//! After opening the run use ITEMS for the view and blocks, then CERTIFY with
//! the vault, System, share and count after the usual four accounts.

use super::PINS;
use alloc::vec::Vec;

pub const OPEN: u8 = 18;

/// The public opening, after the account record. The hall, if present, occupies
/// the remaining bytes. The instruction can carry this directly or by reference.
pub fn opening(record: &[u8], view: &[u8; 32], numbers: &[u8; 24], spend: &[u8; 50], splits: &[[u8; 50]; 4], key: &[u8], hall: &[u8]) -> Vec<u8> {
    [record, view, numbers, spend, splits.as_flattened(), &(key.len() as u32).to_le_bytes(), key, hall].concat()
}

#[derive(Clone, Copy, Debug)]
pub struct Claim<'a> {
    pub leg: u8,
    pub vault: &'a [u8; 32],
    pub state: &'a [u8; 32],
    pub inbox: u64,
    pub pins: &'a [u8; PINS],
    pub to: &'a [u8; 32],
    pub lamports: u64,
    pub nullifier: &'a [u8; 32],
    pub anchor: &'a [u8; 32],
    pub units: u64,
}

impl Claim<'_> {
    /// The last argument is a zero followed by the opening, or the buffer reference.
    pub fn data(&self, salt: u64, brought: &[u8]) -> Vec<u8> {
        [
            &[OPEN][..], &salt.to_le_bytes(), &[self.leg], self.vault, self.state, &self.inbox.to_le_bytes(),
            self.pins, self.to, &self.lamports.to_le_bytes(), self.nullifier, self.anchor, &self.units.to_le_bytes(), brought,
        ].concat()
    }
}
