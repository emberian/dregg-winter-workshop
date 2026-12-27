// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fee meter records what signed orders contribute to a batch.
use std::collections::BTreeMap;
use panzk_zkvm::solana_squared::blind_seq::{Payload, SealedOrder};
use panzk_zkvm::solana_squared::economics::{Prices, Usage, quote};

pub mod flow_orders;
mod note_log;
pub use note_log::NoteLog;

/// An order of a locked batch, opened.
#[derive(Clone, Debug)]
pub struct Unsealed {
    pub order: SealedOrder,
    /// `None`: what was sealed is no payload.
    pub holds: Option<Payload>,
    /// Nothing makes its ciphertext, and the batch's key set was published to show it: it pays for that.
    pub void: bool,
}

/// Meter only placements and paid reservations. The quote rounds each
/// request independently, just as it did when its payer signed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FeeMeter {
    /// Fees retained from earlier batches after any opening draw, before
    /// deposits or public and sealed actions contribute to this batch.
    pub opening_fees: u64,
    pub usage: Usage,
    pub data: u64,
    pub proving: u64,
    pub void_cost: u64,
    pub refunds: BTreeMap<[u8; 32], u64>,
}

impl FeeMeter {
    pub fn add(&mut self, prices: &Prices, usage: Usage) -> Result<(), String> {
        let q = quote(prices, &usage, 0).ok_or("fee quote overflow")?;
        self.usage.bytes = self.usage.bytes.checked_add(usage.bytes).ok_or("batch size overflow")?;
        self.usage.bits = self.usage.bits.checked_add(usage.bits).ok_or("batch trace overflow")?;
        self.data = self.data.checked_add(q.data).ok_or("data quote overflow")?;
        self.proving = self.proving.checked_add(q.proving).ok_or("proving quote overflow")?;
        Ok(())
    }

    pub fn blind(&mut self, prices: &Prices, key_set: u64, blind: &[Unsealed], paid: &[bool]) -> Result<(), String> {
        use panzk_zkvm::solana_squared::slot_encrypt::{Entry, settle_entries};
        let mut spoilers = BTreeMap::new();
        for (b, _) in blind.iter().zip(paid).filter(|(_, ok)| **ok) {
            let o = &b.order;
            self.add(prices, Usage { bytes: o.ciphertext.len() as u64 + 256, bits: o.bits })?;
            // An opened order used the smaller signature. Its entire reserve
            // stayed with it, even when the transaction itself was refused.
            if b.void && o.void.is_some() && spoilers.insert(o.ticket, o.payer).is_some() {
                return Err("duplicate void ticket".into());
            }
        }
        if !spoilers.is_empty() {
            self.void_cost = prices.byte.checked_mul(key_set).ok_or("key set cost overflow")?;
            let entries = spoilers.keys().map(|&ticket| Entry::Void { ticket }).collect::<Vec<_>>();
            // Each void leg authorized the whole reserve. Return its excess
            // over its share of the one published key set through the Till.
            for (ticket, part) in settle_entries(&entries, self.void_cost, self.void_cost) {
                let refund = self.refunds.entry(spoilers[&ticket]).or_default();
                *refund = refund.checked_add(part.refunded).ok_or("void refund overflow")?;
            }
        }
        Ok(())
    }
}
