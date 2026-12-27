// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clearing capacities and account keys shared with the ledger.
use super::routed_nullifiers::hiding::{Circuit, Shape};
use super::shielded_note::ShieldedKey;
use super::{Asset, Digest};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::claim_run::shielded as on_l1;
use crate::bushel_host::digest50;

/// The most intents that one proof clears, those it fills and those it passes over ([`ShieldedKey::slots`]).
pub const SLOTS: usize = 16;

impl ShieldedKey {
    /// The intents that one clearing of the account names at most.
    pub fn slots(&self) -> usize {
        if self.on_l1() { on_l1::SLOTS } else { SLOTS }
    }
}

pub const PROFILE: BinZkProfile = BinZkProfile::Standard128;
pub const SHAPE: Shape = Shape::L8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HidingKey {
    pub asset: Asset,
    pub epoch_slots: u64,
}

impl ShieldedKey {
    /// Reuse the asset and epoch schedule for a new routed account. No existing state
    /// is converted. The Solana verifier for ordinary notes cannot verify routed spends.
    pub fn hiding(&self) -> Result<HidingKey, String> {
        if self.out.is_some() {
            return Err("the clear-note way out does not apply to a hiding account".into());
        }
        Ok(HidingKey { asset: self.asset, epoch_slots: self.epoch_slots })
    }
}

impl HidingKey {
    pub fn digest(&self) -> Digest {
        digest50(
            b"solana-squared.vk.hiding-shielded/v1",
            &[Circuit::l8().digest(), &[PROFILE.id()], &self.asset.to_le_bytes(), &self.epoch_slots.to_le_bytes()],
        )
    }
}
