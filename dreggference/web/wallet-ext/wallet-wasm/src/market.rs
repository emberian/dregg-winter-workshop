// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders on the venues of a network: a pool with concentrated liquidity, order books, and the hall where orders on baskets of goods meet.
//!
//! The wallet makes each digest from the fields it shows, by the code that the ledger's receivers run ([`panzk_unimodular_clearing::ticket`]). It says what
//! an order costs at its worst. What an order comes to is known when its batch is made, and a hall's result can be checked here ([`Cleared::check`]).

use dsig_field::keccak::digest50_framed as digest50;
use panzk_unimodular_clearing::account::{Deposit, Market, shared_back};
use panzk_unimodular_clearing::bind::Terms;
use panzk_unimodular_clearing::order::OrderShape;
use panzk_unimodular_clearing::ticket::{self, Ticket, account_number};
use panzk_unimodular_clearing::unimodular::{
    BasketShape, DualOrderWitness, OrderSide, TightArc, UnimodularOrder, WalrasianCertificate, verify_least_prefix_witness, verify_walrasian_certificate,
};

use crate::engine::step::{self, PLAIN, Root, chain, short, wide};
use crate::engine::{Digest, NATIVE, solana_key};
use crate::intent::{Effect, KeyDesc, Level, Pins, effect, info, of_asset, pinned, warn};
use crate::json::{Hex, Int, Num};
use crate::keys::Account;
use crate::notes::NoteKeys;
use crate::solana::sol;
use crate::spend::{Plan, Shielded};

type H32 = Hex<32>;

record! {
    #[derive(Clone, Debug)]
    pub told struct Good {
        pub asset: Num,
        pub name: String,
    }
}

record! {
    /// What the hall is under, as a node tells it. [`Hall::key`] is what the ledger's account has to be under for it to be true.
    #[derive(Clone, Debug)]
    pub told struct Hall {
        pub goods: Vec<Good>,
        /// Lamports from one price to the next, and how many prices there are.
        pub level: Num,
        pub levels: u32,
        pub most: Num,
        pub start: Num,
        pub open: Num,
        pub clear: Num,
    }
}

impl Hall {
    pub fn market(&self) -> Result<Market, String> {
        let table = (0..u64::from(self.levels.min(1 << 16))).map(|l| l.checked_mul(self.level.0).ok_or("a price")).collect::<Result<_, _>>()?;
        let m = Market {
            money: NATIVE, goods: self.goods.iter().map(|g| g.asset.0).collect(), lot: 1, table, shape: OrderShape::block_256_q8(), facility: None,
            start: self.start.0, open: self.open.0, clear: self.clear.0, committee: [0; 32],
        };
        m.validate().map_err(|_| "a hall that is none")?;
        Ok(m)
    }

    /// The key of the ledger's account that is this hall.
    pub fn key(&self) -> Result<Digest, String> {
        Ok(digest50(b"solana-squared.vk.basket-market/v1", &[&self.market()?.id(), &[]]))
    }

    fn name(&self, asset: u64) -> String {
        self.goods.iter().find(|g| g.asset.0 == asset).map_or_else(|| format!("asset {asset}"), |g| g.name.clone())
    }
}

/// The wallet's account number `number`: the first has SOL, and there is one for each good, at the good's number.
pub fn holding(owner: &[u8; 32], number: u64) -> Root {
    let vk = short(&KeyDesc::Signer { key: Hex(*owner) }.digest());
    dsig_solana_wire::ledger_run::home_of(&vk, None, &PLAIN, number)
}

/// What the wallet signs of the leg that moves `lamports` and `amount` of `asset` in its account `key`.
pub(crate) fn leg(pins: &Pins, me: &[u8; 32], tx: Root, key: Root, (nonce, slot): (u64, u64), lamports: i64, (asset, amount): (u64, i64)) -> Result<Digest, String> {
    let under = short(&KeyDesc::Signer { key: Hex(*me) }.digest());
    let inst = short(&pinned(pins.instance, "instance name")?.0);
    let asset = if amount == 0 { NATIVE } else { asset };
    Ok(wide(&chain(&[tx, key, PLAIN, [lamports as u64, asset, amount as u64, 0], PLAIN, under, inst, [1, nonce, slot, 0]])))
}

/// A movement as lamports and an amount of an asset beside them.
fn beside(asset: u64, n: i64) -> (i64, (u64, i64)) {
    if asset == NATIVE { (n, (NATIVE, 0)) } else { (0, (asset, n)) }
}

pub(crate) fn int(n: u64) -> Result<i64, String> {
    i64::try_from(n).map_err(|_| "an amount".into())
}

fn list(names: &[String]) -> String {
    match names {
        [] => "nothing".into(),
        [one] => one.clone(),
        [most @ .., last] => format!("{} and {last}", most.join(", ")),
    }
}

record! {
    /// An order of the hall.
    #[derive(Clone, Debug)]
    pub struct Basket {
        pub at: H32,
        pub stores: Vec<H32>,
        pub hall: Hall,
        pub batch: Num,
        /// Its number in the table of prices.
        pub limit: Num,
        pub lots: Num,
        pub sell: bool,
        /// The first and the last good.
        pub first: u8,
        pub last: u8,
        pub salt: Hex<24>,
        pub fee: Num,
        /// The updates so far of each account that pays: the first has SOL, and to sell there is one for each good.
        pub nonces: Vec<Num>,
        pub slot: Num,
    }
}

impl Basket {
    pub(crate) fn open(&self, me: &[u8; 32]) -> Result<(Market, Terms, Deposit, u64), String> {
        let m = self.hall.market()?;
        if self.stores.len() != m.goods.len() {
            return Err("a hall with another number of stores than goods".into());
        }
        let t = Ticket {
            batch: self.batch.0, limit: self.limit.0, lots: self.lots.0, sell: self.sell, basket: (self.first, self.last), owner: *me, salt: self.salt.0,
        };
        let (terms, d) = t.open(&m).map_err(|_| "an order that the hall does not take")?;
        Ok((m, terms, d, t.nonce()))
    }

    /// An order that the wallet's own accounts pay for: what is shown, and a digest for each account.
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(String, Vec<Effect>, Vec<Digest>), String> {
        let (title, mut effects, _, digests) = self.paid_by(None, pins, me)?;
        effects.extend([warn("Everybody sees", "this order and your account, as soon as it is in a batch"), info("Good for", format!("slot {} alone, and once", self.slot.0))]);
        Ok((title.into(), effects, digests))
    }

    /// An order that a shielded note pays for.
    pub fn of_note(&self, of: &Shielded, pins: &Pins, me: &Account, notes: &NoteKeys) -> Result<Plan, String> {
        let (_, _, d, _) = self.open(&me.public_key.0)?;
        if d.asset != NATIVE {
            return Err("a note pays for a purchase".into());
        }
        let out = d.amount.checked_add(self.fee.0).ok_or("an amount")?;
        let (title, mut effects, tx, _) = self.paid_by(Some(of.place()), pins, me)?;
        effects.push(warn("Everybody sees", "this order and your account, as soon as it is in a batch"));
        effects.push(warn("What stays hidden", "which note paid. The order names this wallet's account as the one that the goods are for"));
        of.pay(out, &tx, title, effects, pins, me, notes)
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn paid_by(&self, note: Option<Root>, pins: &Pins, me: &Account) -> Result<(&'static str, Vec<Effect>, Root, Vec<Digest>), String> {
        let me = &me.public_key.0;
        let (m, terms, d, nonce) = self.open(me)?;
        let (closes, dead) = m.window(d.batch).ok_or("a batch")?;
        if self.slot.0 >= closes {
            return Err("that batch of the hall has closed".into());
        }
        let payments = ticket::payments(&m, &d);
        if note.is_none() && self.nonces.len() != payments.len() {
            return Err("the updates of another number of accounts than the order is paid from".into());
        }
        let (mut first, mut digests) = (None, vec![]);
        for (i, (only, asset, amount)) in payments.into_iter().enumerate() {
            let store = m.goods.iter().position(|g| *g == asset).map(|i| short(&solana_key(&self.stores[i].0)));
            let from = note.unwrap_or_else(|| holding(me, account_number(&m, asset)));
            let keys: Vec<Root> = [from, short(&solana_key(&self.at.0))].into_iter().chain(store).collect();
            let tx = step::tx_of(&short(&ticket::pay_in(&solana_key(&self.at.0), &[d], only, nonce)), &[], &keys);
            first.get_or_insert(tx);
            if note.is_none() {
                let (lamports, other) = beside(asset, -int(amount)?);
                let fee = if i == 0 { int(self.fee.0)? } else { 0 };
                digests.push(leg(pins, me, tx, from, (self.nonces[i].0, self.slot.0), lamports.checked_sub(fee).ok_or("an amount")?, other)?);
            }
        }
        let tx = first.ok_or("an order that holds nothing")?;

        let names: Vec<String> = m.goods[usize::from(self.first)..=usize::from(self.last)].iter().map(|g| self.hall.name(*g)).collect();
        let price = m.table[terms.limit as usize];
        let lots = |n: u64| if n == 1 { "1 bundle".to_string() } else { format!("{n} bundles") };
        let mut effects = if self.sell && names.len() > 1 {
            vec![
                effect(Level::Pay, "Sells up to", format!("{}, each of one {}", lots(self.lots.0), list(&names))),
                effect(Level::Receive, "For each bundle, at least", sol(price)),
                info("All or nothing", "you never sell a part of a bundle. A good of it that nobody wanted comes back to you, and you keep the bundle's price"),
                info("What nobody buys at that price", "comes back to you"),
            ]
        } else if self.sell {
            vec![
                effect(Level::Pay, "Sells up to", format!("{} of {}", d.amount, names[0])),
                effect(Level::Receive, "For each, at least", sol(price)),
                info("What nobody buys at that price", "comes back to you"),
            ]
        } else if names.len() == 1 {
            vec![
                effect(Level::Receive, "Buys up to", format!("{} of {}", self.lots.0, names[0])),
                effect(Level::Pay, "Costs at most", format!("{}: {} for each. It is held now, and what the price leaves comes back", sol(d.amount), sol(price))),
            ]
        } else {
            vec![
                effect(Level::Receive, "Buys up to", format!("{}, each of one {}", lots(self.lots.0), list(&names))),
                info("All or nothing", "you never get a part of a bundle"),
                effect(Level::Pay, "Costs at most", format!("{}: {} for each bundle. It is held now, and what the prices leave comes back", sol(d.amount), sol(price))),
            ]
        };
        if self.fee.0 != 0 {
            effects.push(effect(Level::Pay, "Fee, filled or not", sol(self.fee.0)));
        }
        effects.extend([
            info("Price", "one for each good, the same for everybody in the batch. The ledger takes no result that breaks your limit"),
            info("When", format!("the hall's batch {} closes at slot {closes}. If nobody resolves it by slot {dead}, you take back what you paid in", d.batch)),
        ]);
        Ok((if self.sell { "Sell in the hall" } else { "Buy in the hall" }, effects, tx, digests))
    }
}

record! {
    /// An order of the hall that a shielded note pays for.
    #[derive(Clone, Debug)]
    pub struct NoteBasket {
        pub of: Shielded,
        pub basket: Basket,
    }
}

record! {
    /// What one of the wallet's accounts takes: the account's updates so far are `nonce`.
    #[derive(Clone, Debug)]
    pub struct Take {
        pub asset: Num,
        /// The deposits that have some of it.
        pub deposits: Vec<H32>,
        pub amount: Num,
        pub nonce: Num,
    }
}

record! {
    /// What orders of the hall came to, taken out into the wallet's accounts.
    #[derive(Clone, Debug)]
    pub struct Collect {
        pub at: H32,
        pub stores: Vec<H32>,
        pub hall: Hall,
        pub takes: Vec<Take>,
        pub slot: Num,
    }
}

impl Collect {
    /// The digests, two for each asset: that it leaves the hall, and that the wallet's account takes it. Each asset goes by a transaction of its own.
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(Vec<Effect>, Vec<Digest>), String> {
        let me = &me.public_key.0;
        let m = self.hall.market()?;
        if self.stores.len() != m.goods.len() || self.takes.is_empty() || !self.takes.is_sorted_by(|a, b| a.asset.0 < b.asset.0) {
            return Err("a hall with another number of stores than goods, or takings out of order".into());
        }
        let (at, ledger) = (solana_key(&self.at.0), solana_key(&pinned(pins.instance, "instance name")?.0));
        let (mut digests, mut effects) = (vec![], vec![]);
        for t in &self.takes {
            let names: Vec<[u8; 32]> = t.deposits.iter().map(|d| d.0).collect();
            let store = m.goods.iter().position(|g| *g == t.asset.0).map(|i| short(&solana_key(&self.stores[i].0)));
            let to = holding(me, account_number(&m, t.asset.0));
            let keys: Vec<Root> = std::iter::once(short(&at)).chain(store).chain([to]).collect();
            let tx = step::tx_of(&short(&ticket::collect(&at, &names, t.asset.0)), &[], &keys);
            let (lamports, other) = beside(t.asset.0, int(t.amount.0)?);
            digests.push(ticket::leave(&ledger, &at, &wide(&tx), &names, Some(t.asset.0)));
            digests.push(leg(pins, me, tx, to, (t.nonce.0, self.slot.0), lamports, other)?);
            let what = if t.asset.0 == NATIVE { sol(t.amount.0) } else { format!("{} of {}", t.amount.0, self.hall.name(t.asset.0)) };
            effects.push(effect(Level::Receive, "Receives", what));
        }
        let all: std::collections::BTreeSet<_> = self.takes.iter().flat_map(|t| t.deposits.iter().map(|d| d.0)).collect();
        effects.push(info("Out of", if all.len() == 1 { "one order of the hall".into() } else { format!("{} orders of the hall", all.len()) }));
        effects.push(info("Good for", format!("slot {} alone", self.slot.0)));
        Ok((effects, digests))
    }
}

record! {
    /// Test money of the network's house, for the wallet's first account.
    #[derive(Clone, Copy, Debug)]
    pub struct Gift {
        pub house: H32,
        pub asset: Num,
        pub lamports: Num,
        pub tokens: Num,
        pub nonce: Num,
        pub slot: Num,
    }
}

impl Gift {
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(Vec<Effect>, Digest), String> {
        let me = &me.public_key.0;
        // The house gives from its account number 1.
        let (from, to) = (holding(&self.house.0, 1), holding(me, 0));
        let salt = short(&digest50(b"solana-squared.house-gift/v1", &[&wide(&to)]));
        let tx = step::tx_of(&salt, &[], &[from, to]);
        let digest = leg(pins, me, tx, to, (self.nonce.0, self.slot.0), int(self.lamports.0)?, (self.asset.0, int(self.tokens.0)?))?;
        let effects = vec![effect(Level::Receive, "Receives", sol(self.lamports.0)), effect(Level::Receive, "And", of_asset(self.asset.0, self.tokens.0)), info("From", "the network's house, once an account. It is test money")];
        Ok((effects, digest))
    }
}

choice! {
    /// The price that an order may not take a venue past.
    #[derive(Clone, Debug)]
    pub enum Limit {
        /// Of a pool with concentrated liquidity: the square root of lamports for a base unit of its token, in Q64.64.
        Root(String),
        /// Of an order book: lamports for a million base units.
        Price(Num),
    }
}

impl Limit {
    fn number(&self) -> Result<u128, String> {
        match self {
            Limit::Root(s) => s.parse::<u128>().ok().filter(|n| n.to_string() == *s && *n < 1 << 96).ok_or("a price".into()),
            Limit::Price(p) => Ok(p.0.into()),
        }
    }

    pub fn effect(&self, sell: bool) -> Result<Effect, String> {
        let per_million = match self {
            // A root under 2^96 without its last 32 bits has a square under 2^128.
            Limit::Root(_) => {
                let r = self.number()? >> 32;
                (((r * r) >> 20) * 1_000_000) >> 44
            }
            Limit::Price(p) => p.0.into(),
        };
        let price = u64::try_from(per_million).map_err(|_| "a price")?;
        let end = if sell { "Not under" } else { "Not over" };
        Ok(info(end, format!("{} for a million base units. If the order would take the price past that, nothing of it is filled", sol(price))))
    }

    /// The digest of an order with this limit, from that of the order.
    pub fn over(&self, order: &Digest) -> Result<Digest, String> {
        Ok(digest50(b"solana-squared.limit-order/v1", &[order, &self.number()?.to_le_bytes()]))
    }
}

record! {
    /// What a slot of an order book becomes.
    #[derive(Clone, Copy, Debug)]
    pub struct Quote {
        pub book: Hex<50>,
        pub asset: Num,
        /// The wallet's number among the book's makers.
        pub maker: Num,
        pub slot: Num,
        pub ask: bool,
        /// Lamports for a million base units of the token.
        pub price: Num,
        /// None: the slot is emptied.
        pub qty: Num,
        pub fee: Num,
        pub until: Num,
        pub owner: H32,
        pub nonce: Num,
    }
}

impl Quote {
    pub fn read(&self, pins: &Pins) -> Result<(String, Vec<Effect>, Digest), String> {
        let words = [self.asset, self.maker, self.slot, Num(self.ask.into()), self.price, self.qty, self.fee, self.until, self.nonce].map(|w| w.0.to_le_bytes()).concat();
        let inst = solana_key(&pinned(pins.instance, "instance name")?.0);
        let digest = digest50(b"solana-squared.quote/v1", &[&inst, &self.book.0, &solana_key(&self.owner.0), &words]);
        let cost = u64::try_from((u128::from(self.price.0) * u128::from(self.qty.0)).div_ceil(1_000_000)).map_err(|_| "an amount")?;
        let (token, coins) = (of_asset(self.asset.0, self.qty.0), sol(cost));
        let (title, mut effects) = match (self.qty.0, self.ask) {
            (0, _) => ("Take an offer out of an order book", vec![info("Slot", format!("{} is emptied. What is left of the offer, and what was paid for it, comes back", self.slot.0))]),
            (_, true) => ("Offer tokens in an order book", vec![effect(Level::Pay, "Holds", token), effect(Level::Receive, "For, when all is taken", coins)]),
            (_, false) => ("Offer SOL in an order book", vec![effect(Level::Pay, "Holds", coins), effect(Level::Receive, "For, when all is taken", token)]),
        };
        if self.qty.0 != 0 {
            effects.push(info("Price", format!("{} for a million base units, to the last lamport. Anybody may take a part", sol(self.price.0))));
            effects.push(info("Until", "you take it out"));
        }
        effects.extend([effect(Level::Pay, "Fee", sol(self.fee.0)), info("Good until", format!("slot {}, for the account's update {}", self.until.0, self.nonce.0))]);
        Ok((title.into(), effects, digest))
    }
}

// --- A result of the hall ---

record! {
    #[derive(Clone, Copy, Debug)]
    pub told struct Filled {
        pub sell: bool,
        pub first: u8,
        pub last: u8,
        /// Lamports a lot.
        pub limit: Num,
        pub lots: Num,
        /// Lots that a buyer gets, or that a seller keeps.
        pub fill: Num,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub told struct Arc {
        pub kind: u8,
        pub at: usize,
    }
}

record! {
    /// A batch as a node says it was cleared.
    #[derive(Clone, Debug)]
    pub told struct Cleared {
        pub goods: usize,
        pub prices: Vec<Int>,
        pub orders: Vec<Filled>,
        pub least: Vec<Arc>,
    }
}

record! {
    /// What the check found: the same number twice, once from what orders are worth and once from the prices, and what each order gains. `back`: the lots of each
    /// good of an order's bundle that nobody took and it has back.
    #[derive(Debug)]
    pub struct Checked {
        pub primal: String,
        pub dual: String,
        pub gains: Vec<String>,
        pub back: Vec<Vec<String>>,
    }
}

impl Cleared {
    /// Goods that sellers brought and nobody took, by good. The result says nothing of them: they follow from the fills, and the certificate has to hold with them.
    fn left(&self) -> Option<Vec<u64>> {
        let mut left = vec![0i128; self.goods];
        for o in &self.orders {
            let n = if o.sell { i128::from(o.lots.0) } else { 0 } - i128::from(o.fill.0);
            left.get_mut(usize::from(o.first)..=usize::from(o.last))?.iter_mut().for_each(|l| *l += n);
        }
        left.into_iter().map(|n| u64::try_from(n).ok()).collect()
    }

    /// Check that no other fills are worth more to these orders, that each has what it wants at the prices, that what nobody took has no price, and that no lower
    /// prices clear.
    pub fn check(&self) -> Result<Checked, String> {
        let k = self.goods;
        let one = |o: &Filled| {
            let shape = BasketShape::IntervalBasket { start: o.first.into(), end: o.last.into() };
            UnimodularOrder::limit(shape, if o.sell { OrderSide::Sell } else { OrderSide::Buy }, int(o.limit.0)?, o.lots.0).map_err(|_| "An order that is none.".to_string())
        };
        let orders = self.orders.iter().map(one).collect::<Result<Vec<_>, String>>()?;
        let prices: Vec<i64> = self.prices.iter().map(|p| p.0).collect();
        if prices.len() != k || orders.iter().any(|o| o.basket.span(k).is_err()) {
            return Err("Prices of other goods.".into());
        }
        let gains = orders.iter().map(|o| o.evaluate_at_prices(&prices).map(|x| x.0)).collect::<Result<Vec<_>, _>>().map_err(|_| "Prices that are none.")?;
        let left = self.left().ok_or("More was bought than sold.")?;
        let c = WalrasianCertificate {
            prices, lot_allocations: self.orders.iter().map(|o| o.fill.0).collect(), dual_witnesses: gains.iter().map(|g| DualOrderWitness { indirect_utility: *g }).collect(),
            venue_minted_sets: 0, free_disposal: left.clone(),
        };
        let v = verify_walrasian_certificate(k, &orders, &vec![0; k], None, &c, false).map_err(|_| "The batch was not cleared as the node says.")?;
        let arc = |a: &Arc| match a.kind {
            0 => Ok(TightArc::ZeroPrice { good: a.at }),
            1 => Ok(TightArc::Disposal { good: a.at }),
            2 => Ok(TightArc::OrderExpand { order_index: a.at }),
            3 => Ok(TightArc::OrderRelease { order_index: a.at }),
            _ => Err("Not a part of a certificate.".to_string()),
        };
        let least = self.least.iter().map(arc).collect::<Result<Vec<_>, _>>()?;
        verify_least_prefix_witness(k, &orders, None, &c, &least).map_err(|_| "It is not shown that no lower prices clear this batch.")?;
        let back = shared_back(&self.orders.iter().map(|o| (o.sell, (o.first, o.last), o.lots.0, o.fill.0)).collect::<Vec<_>>(), &left, 0).ok_or("More is left over than was sold.")?;
        let text = |l: &Vec<u64>| l.iter().map(ToString::to_string).collect();
        Ok(Checked {
            primal: v.total_primal_welfare.to_string(), dual: v.lyapunov_dual_potential.to_string(), gains: gains.iter().map(ToString::to_string).collect(), back: back.iter().map(text).collect(),
        })
    }
}
