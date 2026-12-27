// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sealing an order, for a sender that has the members' roots and none of their pairs. A wallet compiles this and what it stands on, and nothing that opens
//! orders or checks batches.

use super::{Error, Hash, Mode, Setup, SilentColumn, cipher, dirfree, read, xof};

/// The identity that the orders of a round are sealed to, over the batch before with root `anchor`. `lane`: the round's bytes.
pub fn batch_id(lane: &[u8; 49], anchor: &[u8; 50]) -> Hash {
    read(&mut xof(&[b"solana-squared.slot-encrypt.batch/v1", lane, anchor]))
}

/// What an order's plaintext begins with: its identity, ticket and payer. A ciphertext under another ticket or payer
/// opens to no order.
pub(crate) fn bound(id: &Hash, ticket: u32, payer: &Hash) -> Hash {
    read(&mut xof(&[b"solana-squared.slot-encrypt.order/v1", id, &ticket.to_le_bytes(), payer]))
}

/// A seat that did not register this window. It has no column or wrap.
pub const ABSENT: Hash = [0; 32];

/// Signed by the committee after it has agreed on the registrations and
/// checked their proofs and roots. A wallet already pins the first digest.
pub fn window_word(first: &Hash, instance: &Hash, epoch: u64, window: u32, next: &Sealers) -> Hash {
    read(&mut xof(&[b"solana-squared.slot-encrypt.window/v1", first, instance, &epoch.to_le_bytes(), &window.to_le_bytes(), &next.digest()]))
}

/// Whom orders are sealed to for an epoch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sealers {
    pub seed: Hash,
    /// By seat.
    pub roots: Vec<Hash>,
    /// Seats that open an order.
    pub threshold: u32,
}

impl Sealers {
    /// What a wallet pins of them: whoever names other seats, or fewer that open an order, has another digest.
    pub fn digest(&self) -> Hash {
        read(&mut xof(&[b"solana-squared.slot-encrypt.sealers/v1", &self.seed, &self.threshold.to_le_bytes(), &(self.roots.len() as u32).to_le_bytes(), self.roots.as_flattened()]))
    }

    /// The mode with the shortest ciphertext that stays shut for somebody who chooses the seats to corrupt after it is sealed: the compact one
    /// takes 16 seats to open an order.
    pub fn mode(threshold: u32) -> Mode {
        if threshold >= 16 { Mode::RomCompact } else { Mode::Rom48 }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unsealable {
    Keys(Error),
    /// A seat's column that is not under its root, or is not there.
    Columns(dirfree::DirFreeError),
}

/// Whom and what an order is for.
#[derive(Clone, Copy, Debug)]
pub struct Place<'a> {
    pub lane: &'a [u8; 49],
    /// The number of the batch, which the lane has too.
    pub seq: u64,
    /// The root of the batch before.
    pub anchor: &'a [u8; 50],
    /// The members' pair for the batch.
    pub pair: u32,
    pub ticket: u32,
    pub payer: &'a Hash,
}

/// The order that holds `plaintext`, every coin of it from `tape`, 32 bytes that nobody else knows. `columns`: each seat's key for the batch.
pub fn seal(setup: &Setup, sealers: &Sealers, epoch_slots: usize, at: &Place<'_>, columns: &[SilentColumn], plaintext: &[u8], tape: &[u8; 32]) -> Result<Vec<u8>, Unsealable> {
    let (id, t) = (batch_id(at.lane, at.anchor), sealers.threshold as usize);
    let mode = Sealers::mode(sealers.threshold);
    if t > sealers.roots.iter().filter(|r| **r != ABSENT).count() || t < 16 / mode.width() {
        return Err(Unsealable::Keys(Error::Parameters));
    }
    let keys = dirfree::public_keys(setup, &sealers.roots, epoch_slots, &id, at.pair as usize, columns).map_err(Unsealable::Columns)?;
    let framed = [&bound(&id, at.ticket, at.payer)[..], plaintext].concat();
    cipher::BlockCtx::new(setup, at.seq, t, mode, id, &keys).seal(&framed, tape).map_err(Unsealable::Keys)
}
