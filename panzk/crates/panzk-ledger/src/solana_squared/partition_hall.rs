// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hall of a market of claims, in the market's own account (Lean `PanZk.Zkvm.PartitionHall`): orders on runs of its legs meet at one price a leg, a
//! batch at a time, and the market is the venue that makes sets for them or takes sets back.
//!
//! The goods of the hall are the legs: leg `i` is asset `i + 1` of its deposits, and lamports are its money. Whoever sells spends notes of its legs into
//! a deposit; whoever buys pays lamports in. A batch is resolved with every order that waits for it, and nobody signs. The legs' prices add up to what a
//! lot of sets costs (`prices_add_up`), so a batch is a forecast that somebody paid for. What an order comes to leaves as lamports and as notes that say
//! nothing of whose they are.
//!
//! **What is seen**: each order when it is paid for, its owner's key, and what came of it. Not whose notes a seller spent, and not whose the notes are that a
//! buyer has: the key may be one that was made for this order.
//!
//! The browser wallet includes this file.

use std::collections::BTreeMap;

use panzk_unimodular_clearing::Hash as Name;
use panzk_unimodular_clearing::account::{Asset, Deposit, Listed, Market, Resolution, State as Book};
use panzk_unimodular_clearing::bind::Terms;
use panzk_unimodular_clearing::order::OrderShape;
use panzk_unimodular_clearing::unimodular::{TightArc, VenueSetFacility};

use super::partition_key::{MarketKey, records_salt, take, word};
use super::shielded_note::{Hash, NoteRecord, bytes};
use super::step::Root;
use super::{Digest, NATIVE};
use crate::bushel_host::digest50;

/// Sets that a batch makes or takes back are fewer lots than this.
const MOST_SETS: u64 = 1 << 20;

/// The asset of leg `leg` in the hall.
pub fn good(leg: usize) -> Asset {
    leg as u64 + 1
}

/// The market that the hall's orders are of. `None` where there is no hall, or none that a clearing takes.
pub fn market(k: &MarketKey) -> Option<Market> {
    let h = k.hall.as_ref()?;
    let table = (0..u64::from(h.levels.min(1 << 8))).map(|l| l.checked_mul(h.level)).collect::<Option<_>>()?;
    let set_price = i64::try_from(h.lot.checked_mul(k.q)?).ok()?;
    let m = Market {
        money: NATIVE, goods: (0..k.basis.legs()).map(good).collect(), lot: h.lot, table, shape: OrderShape::block_256_q8(),
        facility: Some(VenueSetFacility { set_price, max_sets: MOST_SETS }), start: h.start, open: h.open, clear: h.clear, committee: [0; 32],
    };
    m.validate().ok().map(|()| m)
}

/// What an order comes to: lamports, and so much of each leg.
pub fn comes_to(owed: &[(Asset, u64)]) -> (u64, Vec<(usize, u64)>) {
    let money = owed.iter().find(|x| x.0 == NATIVE).map_or(0, |x| x.1);
    (money, owed.iter().filter(|x| x.0 != NATIVE).map(|x| (x.0 as usize - 1, x.1)).collect())
}

/// What the spends of a seller's notes are bound to: the deposit, and the transaction's salt, which has the records of what is left.
pub fn offer_binding(scope: &Hash, deposit: &Name, salt: &Root) -> Hash {
    digest50(b"solana-squared.partition-offer/v1", &[scope, deposit, &bytes(salt)])[..32].try_into().expect("32 bytes")
}

/// The salt of the transaction in which the deposit `name` leaves, of its name and the records of the notes it makes. An order that comes back as lamports alone makes none, and by its name
/// its owner's next such transaction is another one than this.
pub fn take_salt(name: &Name, notes: &[NoteRecord]) -> Root {
    records_salt(b"take", notes, name)
}

/// What the owner of the deposit `name` signs so that it leaves in the transaction `tx`, which has the salt and whom it pays.
pub fn take_digest(scope: &Hash, tx: &Digest, name: &Name) -> Digest {
    digest50(b"solana-squared.partition-take/v1", &[scope, tx, name])
}

/// The hall as the account has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hall {
    pub book: Book,
    /// Of each leg, what is stranded in the account: sets were made, and no order took that leg of them even for nothing (Lean `State.stranded`).
    pub stranded: Vec<u64>,
    /// Lamports that burned legs would have been paid (Lean `State.burned`). They stay in the account for good, so it holds them beside what everybody may still have of it (`State.port`).
    pub burned: u64,
}

impl Hall {
    pub fn new(legs: usize) -> Self {
        Hall { book: Book::default(), stranded: vec![0; legs], burned: 0 }
    }

    /// What the account's commitment is of.
    pub fn committed(&self) -> Vec<u8> {
        self.stranded.iter().chain([&self.burned]).flat_map(|n| n.to_le_bytes()).chain(self.book.committed()).collect()
    }

    /// What a receiver is shown of it, to follow it to `after` by a move of the deposit `name`.
    pub fn part(&self, name: Option<Name>, after: &Hall) -> Hall {
        Hall { book: self.book.part(name.as_slice(), &after.book), stranded: self.stranded.clone(), burned: self.burned }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.stranded.iter().chain([&self.burned]).flat_map(|n| n.to_le_bytes()).chain(self.book.to_bytes()).collect()
    }

    pub fn from_bytes(m: &Market, b: &[u8]) -> Option<Self> {
        let (stranded, b) = b.split_at_checked(8 * m.goods.len())?;
        let (burned, book) = b.split_first_chunk()?;
        Some(Hall { stranded: stranded.as_chunks().0.iter().map(|c| u64::from_le_bytes(*c)).collect(), burned: u64::from_le_bytes(*burned), book: Book::from_bytes(m, book)? })
    }

    /// A deposit comes in with its order (Lean `Step.payIn`): what it has.
    pub fn pay_in(&mut self, m: &Market, slot: u64, d: &Deposit, t: &Terms) -> Result<(u64, Vec<(usize, u64)>), String> {
        m.backs(d, t).and_then(|()| m.order(t).map(drop)).map_err(refused)?;
        self.book.pay_in(m, slot, *d, None).map_err(refused)?;
        Ok(comes_to(&d.held(m).ok_or("a deposit of nothing")?))
    }

    /// Resolve a batch with all that wait for it (Lean `Step.resolve`): the sets made, or taken back when below zero.
    pub fn resolve(&mut self, m: &Market, slot: u64, r: &Resolution) -> Result<i64, String> {
        if self.book.waiting(r.batch).count() != r.listed.len() || r.sets.unsigned_abs() >= MOST_SETS {
            return Err("a batch without all that wait for it, or with too many sets".into());
        }
        let cross: BTreeMap<Asset, i64> = self.book.resolve(m, slot, r).map_err(refused)?.into_iter().collect();
        let lots = i64::try_from(m.lot).ok().and_then(|l| l.checked_mul(r.sets)).ok_or("an amount")?;
        // The orders have the sets, less what is stranded of each leg, which has no price.
        for (i, stranded) in self.stranded.iter_mut().enumerate() {
            let left = lots.checked_sub(cross.get(&good(i)).copied().unwrap_or(0)).and_then(|n| u64::try_from(n).ok()).ok_or("a leg from nowhere")?;
            *stranded = stranded.checked_add(left).ok_or("an amount")?;
        }
        let set = m.facility.map_or(0, |f| i128::from(f.set_price));
        if i128::from(cross.get(&NATIVE).copied().unwrap_or(0)) != -set * i128::from(r.sets) {
            return Err("sets at another price than theirs".into());
        }
        Ok(lots)
    }

    /// A deposit leaves (Lean `Step.leave`): its owner, and what it comes to.
    pub fn leave(&mut self, m: &Market, slot: u64, name: &Name) -> Result<(Name, u64, Vec<(usize, u64)>), String> {
        let (owner, owed) = self.book.leave(m, slot, &[*name]).map_err(refused)?;
        let (money, legs) = comes_to(&owed);
        Ok((owner, money, legs))
    }

    /// Burn what is stranded of leg `leg`, each of which is paid `each` at the outcome (Lean `Step.burnStranded`). Nothing leaves the account, and nobody has it.
    pub fn burn(&mut self, leg: usize, each: u64) -> Result<(), String> {
        let stranded = self.stranded.get_mut(leg).filter(|n| **n != 0).ok_or("nothing is stranded of such a leg")?;
        self.burned = stranded.checked_mul(each).and_then(|n| n.checked_add(self.burned)).ok_or("an amount")?;
        *stranded = 0;
        Ok(())
    }
}

fn refused(e: panzk_unimodular_clearing::ClearingError) -> String {
    format!("the market's hall: {e:?}")
}

// --- Bytes ---

pub(super) fn put_terms(b: &mut Vec<u8>, t: &Terms) {
    b.extend(t.to_bytes());
}

pub(super) fn read_terms(b: &mut &[u8]) -> Option<Terms> {
    let (market, batch, pad, limit, lots, side) = (take(b)?, word(b)?, u32::try_from(word(b)?).ok()?, word(b)?, word(b)?, word(b)?);
    let t = Terms {
        market, batch, pad, limit, lots, sell: side & 1 == 1, basket: ((side >> 8) as u8, (side >> 16) as u8), holder: take(b)?, owner: take(b)?, salt_money: take(b)?,
        salt_goods: take(b)?,
    };
    (side == u64::from(t.sell) | u64::from(t.basket.0) << 8 | u64::from(t.basket.1) << 16).then_some(t)
}

pub(super) fn put_deposit(b: &mut Vec<u8>, d: &Deposit) {
    b.extend([d.batch, d.asset, u64::from(d.span), d.amount].map(u64::to_le_bytes).as_flattened());
    b.extend([&d.owner[..], &d.tag, &d.salt].concat());
}

pub(super) fn read_deposit(b: &mut &[u8]) -> Option<Deposit> {
    Some(Deposit { batch: word(b)?, asset: word(b)?, span: u8::try_from(word(b)?).ok()?, amount: word(b)?, owner: take(b)?, tag: take(b)?, salt: take(b)? })
}

pub fn put_resolution(b: &mut Vec<u8>, r: &Resolution) {
    b.extend([r.batch, r.listed.len() as u64, r.prices.len() as u64, r.least.len() as u64, r.sets as u64].map(u64::to_le_bytes).as_flattened());
    for l in &r.listed {
        b.extend(l.deposit);
        put_terms(b, &l.terms);
        b.extend(l.fill.to_le_bytes());
    }
    r.prices.iter().map(|p| *p as u64).chain(r.left.iter().copied()).for_each(|n| b.extend(n.to_le_bytes()));
    for a in &r.least {
        let (kind, at) = match *a {
            TightArc::ZeroPrice { good } => (0u64, good),
            TightArc::Disposal { good } => (1, good),
            TightArc::OrderExpand { order_index } => (2, order_index),
            TightArc::OrderRelease { order_index } => (3, order_index),
            TightArc::VenueMerge => (4, 0),
        };
        b.extend([kind, at as u64].map(u64::to_le_bytes).as_flattened());
    }
}

pub fn read_resolution(b: &mut &[u8]) -> Option<Resolution> {
    let (batch, n, k, arcs, sets) = (word(b)?, word(b)?, word(b)?, word(b)?, word(b)? as i64);
    let listed = (0..n).map(|_| Some(Listed { deposit: take(b)?, terms: read_terms(b)?, fill: word(b)? })).collect::<Option<_>>()?;
    let prices = (0..k).map(|_| word(b).map(|p| p as i64)).collect::<Option<_>>()?;
    let left = (0..k).map(|_| word(b)).collect::<Option<_>>()?;
    let arc = |b: &mut &[u8]| {
        let (kind, at) = (word(b)?, usize::try_from(word(b)?).ok()?);
        Some(match kind {
            0 => TightArc::ZeroPrice { good: at },
            1 => TightArc::Disposal { good: at },
            2 => TightArc::OrderExpand { order_index: at },
            3 => TightArc::OrderRelease { order_index: at },
            4 if at == 0 => TightArc::VenueMerge,
            _ => return None,
        })
    };
    let least = (0..arcs).map(|_| arc(b)).collect::<Option<_>>()?;
    Some(Resolution { batch, listed, prices, sets, left, least })
}
