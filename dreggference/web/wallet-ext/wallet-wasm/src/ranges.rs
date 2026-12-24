// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ranges of the pool with concentrated liquidity: one is made from the wallet's first account, and what it is owed comes back there. What is signed is
//! [`panzk_unimodular_clearing::range_ticket`]'s, by which the ledger's receivers check it.

use panzk_unimodular_clearing::range_ticket::{self as ticket, Wanted};

use crate::engine::step::{self, Root, short, wide};
use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Level, Pins, effect, info, of_asset, pinned, warn};
use crate::json::{Hex, Num};
use crate::keys::Account;
use crate::market::{holding, int, leg};
use crate::solana::sol;

type H32 = Hex<32>;

/// A square-root price in Q64.64, in decimal as it is written.
fn root(s: &str) -> Result<u128, String> {
    s.parse::<u128>().ok().filter(|n| n.to_string() == s && *n < 1 << 96).ok_or("a price".into())
}

/// Lamports for a million base units at a square-root price.
fn price(root: u128) -> Result<String, String> {
    let r = root >> 32;
    u64::try_from((((r * r) >> 20) * 1_000_000) >> 44).map(sol).map_err(|_| "a price".into())
}

record! {
    /// Liquidity put between two prices, for `lamports` and `tokens` at most.
    #[derive(Clone, Debug)]
    pub struct Mint {
        /// The pool's address.
        pub at: H32,
        pub asset: Num,
        pub lower: String,
        pub upper: String,
        pub liquidity: Num,
        pub lamports: Num,
        pub tokens: Num,
        /// Tells like ranges apart.
        pub number: Num,
        pub fee: Num,
        pub nonce: Num,
        pub slot: Num,
    }
}

impl Mint {
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(Vec<Effect>, Digest), String> {
        let me = &me.public_key.0;
        let (lower, upper) = (root(&self.lower)?, root(&self.upper)?);
        if lower >= upper || self.liquidity.0 == 0 {
            return Err("a range that is none".into());
        }
        let (at, from) = (solana_key(&self.at.0), holding(me, 0));
        let wanted = Wanted { owner: *me, lower, upper, liquidity: self.liquidity.0 };
        let tx = step::tx_of(&short(&ticket::mint(&at, &wanted, [self.lamports.0, self.tokens.0], self.number.0)), &[], &[from, short(&at)]);
        let out = int(self.lamports.0.checked_add(self.fee.0).ok_or("an amount")?)?;
        let digest = leg(pins, me, tx, from, (self.nonce.0, self.slot.0), -out, (self.asset.0, -int(self.tokens.0)?))?;
        let effects = vec![
            effect(Level::Pay, "Puts in", sol(self.lamports.0)),
            effect(Level::Pay, "And", of_asset(self.asset.0, self.tokens.0)),
            info("What the range does not need", "is owed back to it, and you can take that out"),
            info("Between", format!("{} and {} for a million base units", price(lower)?, price(upper)?)),
            info("Earns", "a part of the pool's fee of each trade while the price is between them, by its part of the liquidity there"),
            warn("What you get back", "is another mix than you put in when the price has moved: outside the range it is all of the one that lost against the other"),
            effect(Level::Pay, "Fee", sol(self.fee.0)),
            info("Good for", format!("the account's update {}, in slot {} alone", self.nonce.0, self.slot.0)),
        ];
        Ok((effects, digest))
    }
}

record! {
    /// Liquidity taken out of a range of the wallet's: what it comes to, and the range's fees, are owed to it then.
    #[derive(Clone, Debug)]
    pub struct Burn {
        pub at: H32,
        pub range: Num,
        /// How often the wallet has signed for it.
        pub acts: Num,
        pub liquidity: Num,
        /// All that the range has.
        pub of: Num,
    }
}

impl Burn {
    pub fn read(&self, pins: &Pins) -> Result<(Vec<Effect>, Digest), String> {
        let at = solana_key(&self.at.0);
        let ledger = solana_key(&pinned(pins.instance, "instance name")?.0);
        let tx = step::tx_of(&short(&ticket::burn(&at, self.range.0, self.acts.0, self.liquidity.0)), &[], &[short(&at)]);
        let part = match self.liquidity.0 {
            0 => "nothing of its liquidity, and the fees it has earned".to_string(),
            n if n == self.of.0 => "all of its liquidity, and the fees it has earned".into(),
            n => format!("{}% of its liquidity, and the fees it has earned", u128::from(n) * 100 / u128::from(self.of.0.max(1))),
        };
        let effects = vec![
            info("Range", self.range.0.to_string()),
            info("Sets aside for you", part),
            info("At", "the price of the batch that has it. The pool keeps the amounts for you until you take them out"),
        ];
        Ok((effects, ticket::burn_signed(&ledger, &at, &wide(&tx), self.range.0, self.acts.0, self.liquidity.0)))
    }
}

record! {
    /// What a range of the wallet's is owed, into the wallet's first account.
    #[derive(Clone, Debug)]
    pub struct Collect {
        pub at: H32,
        pub asset: Num,
        pub range: Num,
        pub acts: Num,
        pub lamports: Num,
        pub tokens: Num,
        pub nonce: Num,
        pub slot: Num,
    }
}

impl Collect {
    /// Two digests: that it leaves the pool, and that the wallet's account takes it.
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(Vec<Effect>, Vec<Digest>), String> {
        let me = &me.public_key.0;
        let (at, to): (Digest, Root) = (solana_key(&self.at.0), holding(me, 0));
        let ledger = solana_key(&pinned(pins.instance, "instance name")?.0);
        let owed = [self.lamports.0, self.tokens.0];
        let tx = step::tx_of(&short(&ticket::collect(&at, self.range.0, self.acts.0, owed)), &[], &[short(&at), to]);
        let digests = vec![
            ticket::collect_signed(&ledger, &at, &wide(&tx), self.range.0, self.acts.0, owed),
            leg(pins, me, tx, to, (self.nonce.0, self.slot.0), int(owed[0])?, (self.asset.0, int(owed[1])?))?,
        ];
        let effects = vec![
            effect(Level::Receive, "Receives", sol(owed[0])),
            effect(Level::Receive, "And", of_asset(self.asset.0, owed[1])),
            info("Out of", format!("range {} of the pool", self.range.0)),
            info("Good for", format!("slot {} alone", self.slot.0)),
        ];
        Ok((effects, digests))
    }
}
