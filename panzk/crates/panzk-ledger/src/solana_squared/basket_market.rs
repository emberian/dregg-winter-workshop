// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts where orders on baskets of goods meet, a batch at a time, at one price a good (Lean `PanZk.Zkvm.BasketMarket`).
//!
//! The account's key is a [`MarketKey`]: the money, up to 32 goods in an order whose runs are baskets, the windows of the batches, a price
//! at which a venue may mint or merge complete sets, and a roster. Its commitment is of the deposits in it ([`State`]), and its port
//! holds just what they may take out. A leg is one [`Move`]:
//!
//! * [`Move::PayIn`]: deposits for a batch that has not closed, paid for by the transaction. What each is for stays behind its tag. Goods that are sold
//!   together come one after another in a step ledger, whose transactions move one asset beside lamports;
//! * [`Move::Resolve`]: a quorum of the roster names the orders that take part, and they are opened with the prices and their fills. The
//!   receiver checks that these are the equilibrium with the least prices, and that every deposit listed holds what its order may
//!   cost. The transaction pays for the sets a venue mints, or takes those it merges;
//! * [`Move::Leave`]: an owner takes out what its orders came to; or its deposits themselves, when they were passed over or the batch died.
//!
//! **Whom to trust for what.** The roster decides who takes part and learns the orders when it opens them. It cannot make the account owe more
//! than it has, fill an order past its limit or at another price than everybody's, or keep a deposit (Lean `port_is_claims`,
//! `filled_within_limit`, `every_deposit_has_an_exit`): those are the receiver's checks. How a roster comes to its list, with orders it
//! holds in shares until the batch closes, is `panzk_unimodular_clearing::slots`.
//!
//! **What is seen.** Of a deposit, its batch, asset, amount and owner from the start: a buyer's limit times its lots, and a seller's lots. The
//! order itself is seen when its batch is resolved, and never if it was passed over.
//!
//! **An open market** has no roster (Lean `PanZk.Zkvm.BasketStores`). Its orders are opened when they are paid for, and a batch is resolved with
//! every deposit that waits for it or not at all: so nobody chooses who takes part, nobody signs, and nobody is passed over but for one who
//! brings more, where a batch has as many as it takes (Lean `passed_over_for_more_alone`, `room_for_more`). It has no venue. Who resolves a batch still chooses among fills that are worth the same to orders at their own limit.
//!
//! **Stores.** In a step ledger an account holds lamports and one other asset. So a market of many goods has a [`Store`] for each: an account
//! that moves only by what a leg of the market in the same transaction leaves to its stores ([`super::fission::Book::settle`]). What the market and its
//! stores hold together is the port of Lean's account (`stores_are_the_port`).

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::Handoff;
use dsig_solana_wire::keccak::HostKeccak256;
pub use panzk_unimodular_clearing::account::{Deposit, Entry, Listed, Market, Resolution, Stage, State};
pub use panzk_unimodular_clearing::bind::Terms;
use panzk_unimodular_clearing::ticket::{self, deposits_bytes};
pub use panzk_unimodular_clearing::{ClearingError, Hash};

use super::evidence::{message_accounts, tx_digest};
use super::operator::{Certificate, certified, signed_by};
use super::shielded_amm::Opening;
use super::step::{Root, short};
use super::{Asset, Delta, Digest, Key, LegStatement};
use crate::bushel_host::digest50;

/// What such an account is under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarketKey {
    /// `market.committee` is the digest of `roster`, and zero in an open market.
    pub market: Market,
    /// `None`: the market is open.
    pub roster: Option<Handoff>,
}

/// What the account of one good of a market is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Store {
    /// The market's account. Another account under the same [`MarketKey`] has stores of its own.
    pub market: Key,
    pub asset: Asset,
}

impl Store {
    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.basket-store/v1", &[&self.market, &self.asset.to_le_bytes()])
    }
}

impl MarketKey {
    pub fn new(mut market: Market, roster: Handoff) -> Self {
        market.committee = roster.digest(&HostKeccak256);
        MarketKey { market, roster: Some(roster) }
    }

    /// A market without a roster.
    pub fn open(mut market: Market) -> Self {
        market.committee = [0; 32];
        MarketKey { market, roster: None }
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.basket-market/v1", &[&self.market.id(), &self.roster.as_ref().map_or(vec![], |r| r.to_bytes().to_vec())])
    }

    fn check(&self) -> Result<(), String> {
        self.market.validate().map_err(|e| format!("a market: {e:?}"))?;
        let ok = match &self.roster {
            Some(r) => self.market.committee == r.digest(&HostKeccak256) && r.numbers_sound(),
            None => self.market.committee == [0; 32] && self.market.facility.is_none(),
        };
        if ok { Ok(()) } else { Err("a market of another roster, or an open one with a venue".into()) }
    }
}

pub fn commitment(s: &State) -> Digest {
    digest50(b"solana-squared.basket-market/v1", &[&s.committed()])
}

/// How a transaction names the deposits it pays for: whoever pays signs the transaction, and nobody can put other deposits in their place.
#[derive(Clone, Debug)]
pub enum Paid {
    /// In a step ledger: the transaction's digest is of [`pay_in_salt`].
    Named { opening: Opening, nonce: u64 },
    /// The transaction's message, whose first signer owns the deposits and signs [`pay_in_digest`] as well.
    Signed { message: Vec<u8>, signature: [u8; 64] },
}

/// The salt of a step ledger's transaction that pays `deposits` into the account `key`.
pub fn pay_in_salt(key: &Key, deposits: &[Deposit], only: Option<Asset>, nonce: u64) -> Root {
    short(&ticket::pay_in(key, deposits, only, nonce))
}

/// What the owner of `deposits` signs to pay them into the account `key` of `ledger` by the transaction `tx`.
pub fn pay_in_digest(ledger: &Digest, key: &Key, tx: &Digest, deposits: &[Deposit]) -> Digest {
    digest50(b"solana-squared.basket-pay-in/v1", &[ledger, key, tx, &deposits_bytes(deposits)])
}

/// What a quorum of the roster signs to resolve a batch of the account `key` of `ledger`.
pub fn result_digest(ledger: &Digest, key: &Key, market: &Market, r: &Resolution) -> Digest {
    digest50(b"solana-squared.basket-result/v1", &[ledger, key, &r.digest(&market.id())])
}

/// What an owner signs to take its deposits `names` out by the transaction `tx`, which says where to.
pub fn leave_digest(ledger: &Digest, key: &Key, tx: &Digest, names: &[Hash], only: Option<Asset>) -> Digest {
    ticket::leave(ledger, key, tx, names, only)
}

#[derive(Clone, Debug)]
pub enum Move {
    /// `opened`: the orders of the deposits, in their order, in an open market. It is empty in another. `only`: the part that is of one asset, as in
    /// [`Move::Leave`].
    PayIn { deposits: Vec<Deposit>, opened: Vec<Terms>, only: Option<Asset>, paid: Paid },
    /// `certificate`: the roster's. An open market has none.
    Resolve { resolution: Resolution, certificate: Option<Certificate> },
    /// `only`: the part that is of one asset. A step ledger's transaction moves one beside lamports.
    Leave { names: Vec<Hash>, only: Option<Asset>, signature: [u8; 64] },
}

/// A leg of such an account.
#[derive(Clone, Debug)]
pub struct MarketLeg {
    pub key: MarketKey,
    pub before: State,
    pub action: Move,
}

/// A state after a move, and what comes into the account by it.
pub type Moved = (State, Vec<Delta>);

fn deltas(all: impl IntoIterator<Item = (Asset, i128)>) -> Result<Vec<Delta>, String> {
    let mut sum: BTreeMap<Asset, i128> = BTreeMap::new();
    all.into_iter().for_each(|(a, n)| *sum.entry(a).or_default() += n);
    let some = sum.into_iter().filter(|x| x.1 != 0);
    some.map(|(asset, n)| Ok(Delta { asset, delta: i64::try_from(n).map_err(|_| "an amount")? })).collect()
}

/// `action` on `before` at `slot`, signatures aside: what the leg must state.
pub fn moved(key: &MarketKey, before: &State, action: &Move, slot: u64) -> Result<Moved, String> {
    key.check()?;
    let (mut s, m) = (before.clone(), &key.market);
    let refused = |e: ClearingError| format!("a market's deposits: {e:?}");
    let d = match action {
        Move::PayIn { deposits, opened, only, .. } => {
            if opened.len() != if key.roster.is_none() { deposits.len() } else { 0 } {
                return Err("orders are opened when they are paid for in an open market, and in no other".into());
            }
            deposits.iter().zip(opened).try_for_each(|(d, t)| m.backs(d, t).and_then(|()| m.order(t).map(drop))).map_err(refused)?;
            deposits.iter().try_for_each(|d| s.pay_in(m, slot, *d, *only).map(drop)).map_err(refused)?;
            let came = deposits.iter().flat_map(|d| d.held(m).unwrap_or_default());
            deltas(came.filter(|h| only.is_none_or(|a| h.0 == a)).map(|(a, n)| (a, n.into())))?
        }
        Move::Resolve { resolution: r, .. } if key.roster.is_none() && s.waiting(r.batch).count() != r.listed.len() => {
            return Err("an open market's batch without all that wait for it".into());
        }
        Move::Resolve { resolution, .. } => deltas(s.resolve(m, slot, resolution).map_err(refused)?.into_iter().map(|(a, n)| (a, n.into())))?,
        Move::Leave { names, only: Some(a), .. } => {
            let (_, n) = s.leave_part(m, slot, names, *a).map_err(refused)?;
            deltas([(*a, -i128::from(n))])?
        }
        Move::Leave { names, .. } => deltas(s.leave(m, slot, names).map_err(refused)?.1.into_iter().map(|(a, n)| (a, -i128::from(n))))?,
    };
    Ok((s, d))
}

impl MarketLeg {
    /// The leg by which `action` takes a market from `before` to `after`, with what a receiver has to see of the first.
    pub fn new(key: MarketKey, before: &State, after: &State, action: Move) -> Self {
        let names: Vec<Hash> = match &action {
            Move::PayIn { deposits, .. } => deposits.iter().map(|d| d.commitment(&key.market)).collect(),
            Move::Resolve { .. } => vec![],
            Move::Leave { names, .. } => names.clone(),
        };
        MarketLeg { before: before.part(&names, after), key, action }
    }

    /// Check the leg that `st` states in `ledger`; `name` is how the ledger names a digest. The account's key is compared by the caller. What is
    /// returned is what the leg does not move itself: its stores have to, in the same transaction.
    pub(super) fn verify(&self, ledger: &Digest, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement) -> Result<Vec<Delta>, String> {
        if name(&commitment(&self.before)) != st.before {
            return Err("not the market's state".into());
        }
        // Signatures first: a certificate of thousands of orders is checked for the roster alone.
        let ok = match &self.action {
            Move::PayIn { deposits, only, paid: Paid::Named { opening, nonce }, .. } => opening.opens(&st.tx, &pay_in_salt(&st.key, deposits, *only, *nonce)),
            // Such a transaction moves any assets.
            Move::PayIn { deposits, only, paid: Paid::Signed { message, signature }, .. } => {
                let payer = *message_accounts(message)?.first().ok_or("a message without a signer")?;
                only.is_none()
                    && tx_digest(message) == st.tx
                    && deposits.iter().all(|d| d.owner == payer)
                    && signed_by(&payer, &pay_in_digest(ledger, &st.key, &st.tx, deposits), signature)
            }
            Move::Resolve { resolution, certificate } => match (&self.key.roster, certificate) {
                (Some(r), Some(c)) => certified(r, &result_digest(ledger, &st.key, &self.key.market, resolution), c),
                (None, None) => true,
                _ => false,
            },
            Move::Leave { names, only, signature } => {
                let first = names.first().and_then(|n| self.before.entry(n)).ok_or("no such deposit")?;
                signed_by(&first.deposit.owner, &leave_digest(ledger, &st.key, &st.tx, names, *only), signature)
            }
        };
        if !ok {
            return Err("a move of the market that nobody signed".into());
        }
        let (after, moves) = moved(&self.key, &self.before, &self.action, st.slot)?;
        if name(&commitment(&after)) != st.after {
            return Err("the market's state after".into());
        }
        let own = st.deltas.iter().map(|d| (d.asset, -i128::from(d.delta)));
        deltas(moves.iter().map(|d| (d.asset, d.delta.into())).chain(own))
    }
}
