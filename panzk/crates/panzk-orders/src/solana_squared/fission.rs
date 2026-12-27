// SPDX-License-Identifier: AGPL-3.0-or-later
//! Market order blocks shared with signed orders.
use super::step::Root;

/// An order as the pool sees it (Lean `Order`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    /// Tokens for lamports; otherwise lamports for tokens.
    pub sell: bool,
    pub amount: u64,
    /// The least its owner takes for `amount`.
    pub least: u64,
}

/// An order with what it was paid, as the proof's digest has it.
pub fn block(ask: &Ask, paid: u64) -> Root {
    [ask.sell as u64, ask.amount, ask.least, paid]
}

/// The first word of an order's block, for the pools that take orders with a price limit: bit 1 says that there is one.
pub fn how(ask: &Ask, limited: bool) -> u64 {
    ask.sell as u64 | (limited as u64) << 1
}

/// An order with what it was paid, as the digest of a pool that takes limits has it (Lean `Slip.blocks`): one without a limit is
/// what [`block`] makes of it, and a limit is a second block.
pub fn blocks(ask: &Ask, limit: Option<u128>, paid: u64) -> Vec<Root> {
    let mut l = vec![block(ask, paid)];
    if let Some(p) = limit {
        l[0][0] = how(ask, true);
        l.push([p as u64, (p >> 64) as u64, 0, 0]);
    }
    l
}
