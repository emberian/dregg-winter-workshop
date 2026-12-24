// SPDX-License-Identifier: AGPL-3.0-or-later
//! An order of an open market as its owner makes it, and the digests by which its owner pays for it and takes out what it came to. A wallet and a
//! ledger's receivers both take them from here.

use dsig_field::keccak::digest50_framed as digest50;

use crate::account::{Asset, Deposit, Market};
use crate::bind::Terms;
use crate::{ClearingError, Hash};

/// How a ledger names an account or a transaction.
pub type Digest = [u8; 50];

/// One order, before it is paid for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket {
    pub batch: u64,
    /// A level of the market's table.
    pub limit: u64,
    pub lots: u64,
    pub sell: bool,
    /// The first and the last good.
    pub basket: (u8, u8),
    pub owner: Hash,
    /// Tells two like orders apart.
    pub salt: [u8; 24],
}

impl Ticket {
    /// The order, and the deposit that backs it.
    pub fn open(&self, market: &Market) -> Result<(Terms, Deposit), ClearingError> {
        let Ticket { batch, limit, lots, sell, basket, owner, salt } = *self;
        let terms = Terms { market: market.id(), batch, pad: 0, limit, lots, sell, basket, holder: owner, owner, salt_money: salt, salt_goods: salt };
        let (asset, span, amount) = market.collateral(&terms)?;
        Ok((terms, Deposit { batch, asset, span, amount, owner, tag: terms.tag(), salt }))
    }

    /// Tells the transactions apart that pay for like deposits.
    pub fn nonce(&self) -> u64 {
        u64::from_le_bytes(self.salt[..8].try_into().expect("8 bytes"))
    }
}

pub fn deposits_bytes(l: &[Deposit]) -> Vec<u8> {
    l.iter().flat_map(|d| [&d.batch.to_le_bytes()[..], &d.asset.to_le_bytes(), &[d.span], &d.amount.to_le_bytes(), &d.owner, &d.tag, &d.salt].concat()).collect()
}

/// What the salt of a step ledger's transaction is of that pays `deposits` into the market's account `key`: all of them, or the part that is of one asset.
pub fn pay_in(key: &Digest, deposits: &[Deposit], only: Option<Asset>, nonce: u64) -> Digest {
    digest50(b"solana-squared.basket-paid/v1", &[key, &deposits_bytes(deposits), &nonce.to_le_bytes(), &part(only)])
}

/// Bytes of what a sealed order holds, in a market of so many goods: whoever seals one fills it up with spaces to this, so that its length says neither its side
/// nor its goods.
pub fn sealed_len(goods: usize) -> usize {
    // The order's fields as JSON, and a signature for each good.
    (640 + 132 * goods).next_multiple_of(256)
}

fn part(only: Option<Asset>) -> Vec<u8> {
    only.map_or(vec![], |a| a.to_le_bytes().to_vec())
}

/// The transactions by which a deposit comes into an account of a step ledger, which move one asset each beside its money: what each names as its part, the
/// asset and the amount.
pub fn payments(market: &Market, d: &Deposit) -> Vec<(Option<Asset>, Asset, u64)> {
    let held = d.held(market).unwrap_or_default();
    let alone = held.len() == 1;
    held.into_iter().map(|(a, n)| ((!alone).then_some(a), a, n)).collect()
}

/// What an owner signs to take its deposits `names` out of the account `key` of `ledger` by the transaction `tx`, which says where to: all of them, or
/// the part that is of one asset.
pub fn leave(ledger: &Digest, key: &Digest, tx: &Digest, names: &[Hash], only: Option<Asset>) -> Digest {
    digest50(b"solana-squared.basket-leave/v1", &[ledger, key, tx, names.as_flattened(), &part(only)])
}

/// What the salt is of the transaction in which the part of the deposits `names` leaves that is of `asset`. It leaves once.
pub fn collect(key: &Digest, names: &[Hash], asset: Asset) -> Digest {
    digest50(b"solana-squared.basket-collect/v1", &[key, names.as_flattened(), &asset.to_le_bytes()])
}

/// The number of an owner's account for `asset` among those under its key: its first account has money.
pub fn account_number(market: &Market, asset: Asset) -> u64 {
    if asset == market.money { 0 } else { asset }
}
