// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an action pays (Lean `SequencerEconomics.quote`): a wallet has this file too.

pub(super) const BPS: u128 = 10_000;

/// Lean `up`.
fn up(a: u128, b: u128) -> u128 {
    a.div_ceil(b)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prices {
    /// Lamports a published byte.
    pub byte: u64,
    /// Millionths of a lamport a committed trace bit.
    pub bit: u64,
    /// Basis points over the two.
    pub margin: u64,
}

/// What an action costs whoever publishes and proves it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Usage {
    pub bytes: u64,
    pub bits: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quote {
    pub data: u64,
    pub proving: u64,
    pub margin: u64,
    pub tip: u64,
}

impl Quote {
    pub fn total(&self) -> Option<u64> {
        [self.data, self.proving, self.margin, self.tip].into_iter().try_fold(0u64, u64::checked_add)
    }
}

/// `None` where a part leaves 64 bits.
pub fn quote(p: &Prices, u: &Usage, tip: u64) -> Option<Quote> {
    let data = u128::from(u.bytes) * u128::from(p.byte);
    let proving = up(u128::from(u.bits) * u128::from(p.bit), 1_000_000);
    let margin = up(data.checked_add(proving)?.checked_mul(p.margin.into())?, BPS);
    let q = Quote { data: data.try_into().ok()?, proving: proving.try_into().ok()?, margin: margin.try_into().ok()?, tip };
    q.total().map(|_| q)
}

/// Lamports that a sealed order pays: its bytes with those of its fees and signatures, the trace bits it asks for, a margin and the tip.
pub fn sealed_fee(p: &Prices, ciphertext: usize, bits: u64, tip: u64) -> Option<u64> {
    quote(p, &Usage { bytes: (ciphertext as u64).checked_add(256)?, bits }, tip)?.total()
}

/// What an order under slot encryption pays when it opens, and when it does not: then the batch's key set of `key_set` bytes too.
pub fn sealed_fees(p: &Prices, key_set: u64, ciphertext: usize, bits: u64, tip: u64) -> Option<[u64; 2]> {
    let fee = sealed_fee(p, ciphertext, bits, tip)?;
    Some([fee, fee.checked_add(key_set.checked_mul(p.byte)?)?])
}
