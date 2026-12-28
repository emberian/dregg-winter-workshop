// SPDX-License-Identifier: AGPL-3.0-or-later
//! A leg of a claims market on its way out of a frozen vault.
//! Lean checks its asset and units in FrozenEscape.noteKey, and its value
//! and the holding account in SolanaLift.Shown.EscapePartition.

use super::{Market, Outcome, leg_asset, split_pins};
use super::super::frozen_escape::{EscapeItem, Item, Pins, prove_note};
use super::super::shielded_note::{CIRCUITS, Hash, Owned, bytes, hash32};
use super::super::step::LIMIT;
use dreggference_wire::pool5::pool5_nullifier;
use dsig_solana_wire::escape_item::partition;

/// Everything public that the holder sends, including the proof. The spend
/// key, note opening and Merkle path do not go in the public buffer.
pub struct ClaimExit {
    pub item: EscapeItem,
    pub leg: u8,
    pub units: u64,
    pub opening: Vec<u8>,
    pub items: Vec<Vec<u8>>,
}

impl ClaimExit {
    pub fn data(&self, salt: u64, vault: &Hash, state: &Hash, inbox: u64, pins: &Pins, brought: &[u8]) -> Vec<u8> {
        let Item::Note { root, nullifier } = &self.item.item else { unreachable!("a claim leaves by a note proof") };
        partition::Claim {
            leg: self.leg, vault, state, inbox, pins: &pins.to_bytes(), to: &self.item.to, lamports: self.item.amount,
            nullifier, anchor: root, units: self.units,
        }.data(salt, brought)
    }
}

impl Market {
    /// The frozen price of this note and the id which also records any earlier spend.
    pub fn frozen_claim(&self, owned: &Owned) -> Result<(u8, u64, Hash), String> {
        if !self.key.sound() {
            return Err("invalid market key".into());
        }
        let leg = (0..self.key.basis.legs()).find(|&i| leg_asset(&self.scope, i) == owned.note.asset_id).ok_or("a note of another market")?;
        let prices = self.key.pays(&self.state.outcome.unwrap_or(Outcome::Failure)).ok_or("invalid market basis")?;
        let amount = prices[leg].checked_mul(owned.note.amount).filter(|&n| n < LIMIT).ok_or("claim amount out of range")?;
        let cm = owned.note.commitment();
        let at = self.leaves.iter().position(|l| l == &cm).ok_or("no such note in this market")?;
        Ok((leg as u8, amount, pool5_nullifier(&owned.key, &cm, at as u64, &self.scope)))
    }

    /// Use the market's own archive for the absence proof, including closed epochs.
    pub fn escape_claim(&self, owned: &Owned, to: &Hash, vault: &Hash, state: &Hash, record: &[u8], tier: u8, seed: Hash) -> Result<ClaimExit, String> {
        let (leg, amount, nf) = self.frozen_claim(owned)?;
        if amount == 0 {
            return Err("this leg is worth no lamports at the freeze".into());
        }
        let items = self.state.view.show_unspent(&self.archive, &[nf])?;
        let at = self.leaves.iter().position(|l| l == &owned.note.commitment()).ok_or("no such note")? as u32;
        let (path, root) = self.tree.opening(at).ok_or("no opening for the note")?;
        if !self.state.view.anchors.contains(&root) {
            return Err("the market does not keep this note root".into());
        }
        let bind = hash32(b"solana-squared.frozen-claim/v1", &[&self.scope, vault, state, to, &amount.to_le_bytes()]);
        let (nullifier, proof) = prove_note(owned, at.into(), &path, &root, &self.scope, &bind, tier, seed)?;
        let item = EscapeItem { item: Item::Note { root, nullifier }, to: *to, amount, proof };
        let opening = partition::opening(
            record, &bytes(&self.state.view.commitment()), &self.state.numbers().try_into().expect("three words"),
            &CIRCUITS[0], &split_pins(self.key.basis.legs()), &self.key.to_bytes(), &self.state.hall.as_ref().map_or_else(Vec::new, |h| h.committed()),
        );
        Ok(ClaimExit { item, leg, units: owned.note.amount, opening, items })
    }
}
