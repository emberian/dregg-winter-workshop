// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets of claims that add up (`panzk_zkvm::solana_squared::partition_market`): a set paid for, its legs found among everybody's notes, paid on, given
//! back and redeemed.
//!
//! The wallet makes the market's key from what the node tells of it ([`Claims::key`]), for whoever asks to compare with the ledger's. What a split makes is a
//! note of each leg. The ledger sees commitments, and records that the notes' owners alone read; that they are what was paid for, a proof made on this device
//! says.

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_field::keccak::digest50_framed as digest50;
use panzk_unimodular_clearing::ticket::{self, Ticket};
use zeroize::Zeroizing;

use crate::engine::market_rule::Rule;
use crate::engine::partition_hall::{self, offer_binding, take_digest, take_salt};
use crate::engine::partition_key::{
    Basis, ClaimJob, HallTerms, MarketKey, Outcome, Payout, Splitting, To, becomes, leave_binding, leg_asset, pay_binding, spend_salt, split_salt,
};
use crate::engine::shielded_note::{CIRCUITS, Hash, Job, NoteRecord, Owned, Spending, scope};
use crate::engine::step::{self, Root, short};
use crate::engine::{Digest, NATIVE, solana_key};
use crate::intent::{Effect, Level, Pins, danger, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::keys::Account;
use crate::market::{holding, int, leg};
use crate::notes::{NoteKeys, Record, address};
use crate::solana::sol;
use crate::spend::{Plan as NotePlan, Profile, Shielded};

type H32 = Hex<32>;

choice! {
    /// What each leg is paid.
    #[derive(Clone, Debug)]
    pub enum Shape {
        Ranges { cuts: Vec<Num> },
        Tranches { attach: Vec<Num> },
        Loan { unit: Num, owed: Vec<Num> },
        Forecast { cells: u32, width: Num, degree: u32 },
        Curve { degree: u32, knots: Vec<Num>, step: Num },
    }
}

record! {
    /// Where the legs trade in the market's own account.
    #[derive(Clone, Debug)]
    pub struct Hall {
        lot: Num,
        level: Num,
        levels: u32,
        start: Num,
        open: Num,
        clear: Num,
    }
}

record! {
    /// A market as anybody sees it.
    #[derive(Clone, Debug)]
    pub struct Claims {
        pub address: H32,
        shape: Shape,
        legs: Vec<String>,
        q: Num,
        opens: Num,
        deadline: Num,
        epoch_slots: Num,
        /// How the number is taken from the states of chains, in the bytes that the account's key is made of (`market_rule::Rule`).
        rule: Bytes,
        hall: Option<Hall>,
        profile: Profile,
        /// Every note's commitment, in order, every nullifier, and every record.
        leaves: Vec<H32>,
        spent: Vec<H32>,
        records: Vec<Record>,
        /// Whether the node has every record that there was.
        records_whole: Option<bool>,
    }
}

record! {
    /// A note of this wallet in a market.
    #[derive(Clone, Debug)]
    pub struct Holding {
        leg: u32,
        amount: Num,
        commitment: H32,
    }
}

/// A note of this wallet, its leg and where it is.
struct Mine {
    owned: Owned,
    leg: usize,
    at: u32,
}

impl Claims {
    fn terms(&self) -> Result<MarketKey, String> {
        let nums = |l: &[Num]| l.iter().map(|n| n.0).collect();
        let basis = match &self.shape {
            Shape::Ranges { cuts } => Basis::Ranges { cuts: nums(cuts) },
            Shape::Tranches { attach } => Basis::Tranches { attach: nums(attach) },
            Shape::Loan { unit, owed } => Basis::Waterfall { unit: unit.0, owed: nums(owed) },
            Shape::Forecast { cells, width, degree } => Basis::Spline { cells: *cells, width: width.0, degree: *degree },
            Shape::Curve { degree, knots, step } => Basis::Knots { degree: *degree, knots: nums(knots), step: step.0 },
        };
        let mut rest = &self.rule.0[..];
        let rule = Rule::read(&mut rest).filter(|_| rest.is_empty()).ok_or("a rule that the wallet does not read")?;
        let k = MarketKey {
            basis, q: self.q.0, rule,
            opens: self.opens.0, deadline: self.deadline.0, epoch_slots: self.epoch_slots.0,
            hall: self.hall.as_ref().map(|h| HallTerms { lot: h.lot.0, level: h.level.0, levels: h.levels, start: h.start.0, open: h.open.0, clear: h.clear.0 }),
        };
        if k.sound() && k.basis.legs() == self.legs.len() { Ok(k) } else { Err("a market whose legs do not add up".into()) }
    }

    /// The key of the ledger's account that is this market.
    pub fn key(&self) -> Result<Digest, String> {
        Ok(self.terms()?.digest())
    }

    fn scope(&self, pins: &Pins) -> Result<Hash, String> {
        Ok(scope(&short(&pinned(pins.instance, "instance name")?.0), &short(&self.address.0)))
    }

    fn mine(&self, keys: &NoteKeys, scope: &Hash) -> Vec<Mine> {
        let one = |r: &Record| {
            let owned = keys.own(r)?;
            let leg = (0..self.legs.len()).find(|i| leg_asset(scope, *i) == owned.note.asset_id)?;
            // Where the tree has it, whatever the record says.
            let cm = owned.note.commitment();
            let at = self.leaves.iter().position(|l| l.0 == cm)?;
            let gone = self.spent.iter().any(|s| s.0 == keys.nullifier(&cm, at as u64, scope));
            (!gone && owned.note.amount != 0).then_some(Mine { owned, leg, at: at as u32 })
        };
        self.records.iter().filter_map(one).collect()
    }

    pub fn holdings(&self, pins: &Pins, keys: &NoteKeys) -> Result<Vec<Holding>, String> {
        let mine = self.mine(keys, &self.scope(pins)?).into_iter();
        Ok(mine.map(|m| Holding { leg: m.leg as u32, amount: Num(m.owned.note.amount), commitment: Hex(m.owned.note.commitment()) }).collect())
    }

    /// The least note of leg `leg` that has `amount`.
    fn pick(&self, mine: &[Mine], leg: usize, amount: u64) -> Result<(Owned, u32), String> {
        let least = mine.iter().filter(|m| m.leg == leg && m.owned.note.amount >= amount).min_by_key(|m| (m.owned.note.amount, m.at));
        let name = self.legs.get(leg).ok_or("no such leg")?;
        least.map(|m| (m.owned, m.at)).ok_or_else(|| format!("no unspent note of this wallet has {amount} of \"{name}\""))
    }

    fn tree(&self) -> Result<SparsePool5Tree, String> {
        let mut t = SparsePool5Tree::new(POOL5_QUAD_DEPTH).ok_or("a tree")?;
        self.leaves.iter().try_for_each(|l| t.insert(l.0).map(drop)).ok_or("the market's notes are no tree")?;
        Ok(t)
    }

    fn about(&self) -> [Effect; 2] {
        [info("Market", crate::solana::base58(&self.address.0)), self.profile.effect()]
    }
}

record! {
    /// The wallet's first account as a leg of the transaction finds it.
    #[derive(Clone, Copy, Debug)]
    pub struct At {
        nonce: Num,
        slot: Num,
    }
}

choice! {
    /// Whose lamports pay for a set.
    #[derive(Clone, Debug)]
    pub enum Payer {
        Account(At),
        Note(Box<Shielded>),
    }
}

impl Payer {
    /// Its part in the transaction of `salt` by which `out` lamports go to the account `market`: a digest to sign, or a spend.
    fn pays(&self, pins: &Pins, me: &Account, keys: &NoteKeys, out: u64, salt: &Root, market: Root) -> Result<(Vec<Digest>, Option<NotePlan>), String> {
        match self {
            Payer::Account(a) => {
                let from = holding(&me.public_key.0, 0);
                let tx = step::tx_of(salt, &[], &[from, market]);
                Ok((vec![leg(pins, &me.public_key.0, tx, from, (a.nonce.0, a.slot.0), -int(out)?, (NATIVE, 0))?], None))
            }
            Payer::Note(of) => Ok((vec![], Some(of.pay(out, &step::tx_of(salt, &[], &[of.place(), market]), "", vec![], pins, me, keys)?))),
        }
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Split {
        of: Claims,
        sets: Num,
        /// A payment address for each leg. Without one the wallet keeps it.
        to: Vec<Option<Bytes>>,
        fee: Num,
        /// Tells two like splits apart.
        random: H32,
        from: Payer,
    }
}

record! {
    /// Give back a note of each leg, for what the sets cost.
    #[derive(Clone, Debug)]
    pub struct Merge {
        of: Claims,
        sets: Num,
        fee: Num,
        at: At,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Redeem {
        of: Claims,
        leg: u32,
        amount: Num,
        /// What the market says that one of each leg is paid.
        number: Option<Num>,
        fee: Num,
        at: At,
    }
}

record! {
    /// Pay some of a leg to a payment address.
    #[derive(Clone, Debug)]
    pub struct Hand {
        of: Claims,
        leg: u32,
        amount: Num,
        to: Bytes,
    }
}

record! {
    /// What the page gets beside the proofs.
    #[derive(Clone, Debug)]
    pub struct Public {
        records: Vec<Record>,
        nonce: Num,
        /// Of what leaves the hall, and then of the leg of the wallet's account, where it has one.
        signatures: Vec<Hex<64>>,
        /// What is left of the shielded note that paid.
        change: Option<Record>,
    }
}

/// An act read, before it is approved.
pub struct Plan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    profile: Profile,
    split: Option<Splitting>,
    spends: Vec<Spending>,
    /// The note of the shielded account that pays.
    paid: Option<NotePlan>,
    records: Vec<NoteRecord>,
    nonce: u64,
    signs: Vec<Digest>,
}

impl Plan {
    /// The digest of what is proved and signed.
    pub fn shown(&self) -> Digest {
        let spends: Vec<u8> = self.spends.iter().flat_map(|s| [s.binding, s.root, s.nullifier()].concat()).collect();
        let made: Vec<u8> = self.records.iter().flat_map(|r| r.cm).collect();
        let sets = self.split.as_ref().map_or(vec![], |s| s.of.iter().flat_map(|(l, n)| [*l as u64, *n]).flat_map(u64::to_le_bytes).chain(s.scope).collect());
        let paid = self.paid.as_ref().map_or(vec![], |p| p.shown().to_vec());
        digest50(b"solana2-wallet.claims/v1", &[&[self.profile as u8], &spends, &made, &sets, &paid, &self.nonce.to_le_bytes(), self.signs.as_flattened()])
    }

    pub fn digests(&self) -> &[Digest] {
        &self.signs
    }

    /// The job for the prover on this device, and what the page gets beside its answer.
    pub fn job(self, seed: [u8; 32], signatures: Vec<[u8; 64]>) -> Option<(Option<Zeroizing<Vec<u8>>>, Public)> {
        let one = |(i, (profile, circuit, spending))| {
            let seed = digest50(b"solana2-wallet.claims-seed/v1", &[&seed, &[i as u8]])[..32].try_into().expect("32 bytes");
            Job { profile, seed, circuit, spending }
        };
        let (paid, change) = self.paid.map_or((None, None), |p| {
            let (s, change) = p.parts();
            (Some(s), change)
        });
        let spends: Vec<Job> = self.spends.into_iter().map(|s| (self.profile.of(), CIRCUITS[0], s)).chain(paid).enumerate().map(one).collect();
        // An account's order needs a signature alone.
        let proves = self.split.is_some() || !spends.is_empty();
        let job = ClaimJob { profile: self.profile.of(), seed, split: self.split, spends };
        let records = self.records.into_iter().map(Record::from).collect();
        let job = if proves { Some(job.to_bytes()?) } else { None };
        Some((job, Public { records, nonce: Num(self.nonce), signatures: signatures.into_iter().map(Hex).collect(), change }))
    }
}

fn some(n: u64, what: &str) -> String {
    if n == 1 { format!("1 {what}") } else { format!("{n} {what}s") }
}

impl Split {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let (terms, at) = (self.of.terms()?, self.of.scope(pins)?);
        let legs = self.of.legs.len();
        if self.sets.0 == 0 || self.to.len() != legs {
            return Err("a split of nothing, or without a word on every leg".into());
        }
        let cost = terms.q.checked_mul(self.sets.0).ok_or("an amount")?;
        let out = cost.checked_add(self.fee.0).filter(|n| *n < 1 << 62).ok_or("an amount")?;
        let secret = |what: &[u8], i: usize| keys.secret(what, &[&self.random.0, &at, &[i as u8]]);
        let own = |i: usize| keys.at(u64::from_le_bytes(secret(b"claims/address", i)[..8].try_into().expect("8 bytes")));
        let to = self.to.iter().enumerate().map(|(i, t)| t.as_ref().map_or_else(|| Ok(own(i)), |t| address(&t.0))).collect::<Result<Vec<_>, String>>()?;
        let split = Splitting::new(at, (0..legs).map(|i| (i, self.sets.0)).collect(), |i| to[i].clone(), &secret(b"claims/split", 0))?;
        let nonce = u64::from_le_bytes(secret(b"claims/nonce", 0)[..8].try_into().expect("8 bytes")) >> 1;
        let salt = split_salt(&split.records, nonce);
        let market = short(&self.of.address.0);
        let mut effects = vec![effect(Level::Pay, "Pays", format!("{} for {}", sol(cost), some(self.sets.0, "set")))];
        for (i, name) in self.of.legs.iter().enumerate() {
            effects.push(match &self.to[i] {
                None => effect(Level::Receive, "You get", format!("{} of \"{name}\"", self.sets.0)),
                Some(t) => danger("Somebody else gets", format!("{} of \"{name}\": the payment address {}", self.sets.0, crate::json::hex(&digest50(b"solana2-wallet/address/v1", &[&t.0])[..16]))),
            });
        }
        effects.push(info("Together", format!("the legs of a set are always paid {}, whatever the number is. Nobody can be liquidated", sol(terms.q))));
        effects.push(effect(Level::Pay, "Fee", sol(self.fee.0)));
        let (signs, paid) = self.from.pays(pins, me, keys, out, &salt, market)?;
        effects.push(warn("Everybody sees", match &self.from {
            Payer::Account(_) => "that this account paid for so many sets, and not whom the legs are for",
            Payer::Note(_) => "that so many sets were paid for, and neither who paid nor whom the legs are for",
        }));
        effects.extend(self.of.about());
        let records = split.records.clone();
        Ok(Plan { title: "Make sets of claims", effects, profile: self.of.profile, split: Some(split), spends: vec![], paid, records, nonce, signs })
    }
}

/// Notes of legs that are spent, all of one amount.
struct Leaving<'a> {
    of: &'a Claims,
    kind: &'a [u8],
    /// The legs that are spent, and as much of each.
    legs: Vec<usize>,
    amount: u64,
    /// What each spend is bound to, of what leaves (`partition_market::redeem_binding`).
    says: Vec<u64>,
    fee: u64,
}

impl Leaving<'_> {
    /// Into the wallet's first account: the spends, the records of what is left, and the transaction.
    fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<(Vec<Spending>, Vec<NoteRecord>, Root), String> {
        let (at, to) = (self.of.scope(pins)?, holding(&me.public_key.0, 0));
        let bound = |salt: &Root| leave_binding(&at, self.kind, &self.says, &Payout { to: To::Here(to), fee: self.fee, salt: *salt }, &[]);
        let (spends, records, salt) = self.spends(pins, keys, bound)?;
        Ok((spends, records, step::tx_of(&salt, &[], &[short(&self.of.address.0), to])))
    }

    /// The spends, bound to what `bound` makes of the transaction's salt; the records of what is left; and that salt.
    fn spends(&self, pins: &Pins, keys: &NoteKeys, bound: impl Fn(&Root) -> Hash) -> Result<(Vec<Spending>, Vec<NoteRecord>, Root), String> {
        let at = self.of.scope(pins)?;
        let (mine, tree) = (self.of.mine(keys, &at), self.of.tree()?);
        let picked = self.legs.iter().map(|l| self.of.pick(&mine, *l, self.amount)).collect::<Result<Vec<_>, _>>()?;
        let one = |(owned, place): &(Owned, u32)| {
            let nf = keys.nullifier(&owned.note.commitment(), u64::from(*place), &at);
            let m = keys.secret(b"claims/change", &[&nf, self.kind, &self.amount.to_le_bytes()]);
            becomes(owned, self.amount, None, &keys.at(u64::from_le_bytes(m[..8].try_into().expect("8 bytes"))), &m)
        };
        let made = picked.iter().map(one).collect::<Result<Vec<_>, _>>()?;
        let records: Vec<NoteRecord> = made.iter().flat_map(|m| m.1.clone()).collect();
        let salt = spend_salt(&records);
        let binding = bound(&salt);
        let spend = |((owned, place), (made, _)): (&(Owned, u32), &([_; 3], _))| Spending::new(at, binding, owned, *place, &tree, *made, self.amount);
        let spends = picked.iter().zip(&made).map(spend).collect::<Option<Vec<_>>>().ok_or("a note that is not in the tree")?;
        Ok((spends, records, salt))
    }
}

impl Merge {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let terms = self.of.terms()?;
        let gets = terms.q.checked_mul(self.sets.0).and_then(|n| n.checked_sub(self.fee.0)).filter(|n| *n != 0).ok_or("less than the fee")?;
        let l = Leaving { of: &self.of, kind: b"merge", legs: (0..self.of.legs.len()).collect(), amount: self.sets.0, says: vec![self.sets.0], fee: self.fee.0 };
        let (spends, records, tx) = l.plan(pins, me, keys)?;
        let to = holding(&me.public_key.0, 0);
        let signs = leg(pins, &me.public_key.0, tx, to, (self.at.nonce.0, self.at.slot.0), int(gets)?, (NATIVE, 0))?;
        let mut effects = vec![
            effect(Level::Pay, "Gives back", format!("{}: as many of each leg", some(self.sets.0, "set"))),
            effect(Level::Receive, "You get", format!("{}, after a fee of {}", sol(gets), sol(self.fee.0))),
            warn("Everybody sees", "that this account was paid for so many sets, and not which notes they were"),
        ];
        effects.extend(self.of.about());
        Ok(Plan { title: "Give sets of claims back", effects, profile: self.of.profile, split: None, spends, paid: None, records, nonce: 0, signs: vec![signs] })
    }
}

impl Redeem {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let (terms, leg_) = (self.of.terms()?, self.leg as usize);
        let outcome = self.number.map_or(Outcome::Failure, |n| Outcome::Valid(n.0));
        let each = *terms.pays(&outcome).ok_or("the market's legs")?.get(leg_).ok_or("no such leg")?;
        let gets = each.checked_mul(self.amount.0).and_then(|n| n.checked_sub(self.fee.0)).filter(|n| *n != 0).ok_or("it is worth no more than the fee")?;
        let l = Leaving { of: &self.of, kind: b"redeem", legs: vec![leg_], amount: self.amount.0, says: vec![leg_ as u64, self.amount.0], fee: self.fee.0 };
        let (spends, records, tx) = l.plan(pins, me, keys)?;
        let to = holding(&me.public_key.0, 0);
        let signs = leg(pins, &me.public_key.0, tx, to, (self.at.nonce.0, self.at.slot.0), int(gets)?, (NATIVE, 0))?;
        let mut effects = vec![
            effect(Level::Pay, "Redeems", format!("{} of \"{}\", at {} each", self.amount.0, self.of.legs[leg_], sol(each))),
            effect(Level::Receive, "You get", format!("{}, after a fee of {}", sol(gets), sol(self.fee.0))),
            warn("Everybody sees", "that this account was paid for so many of that leg, and not which note it was"),
        ];
        effects.extend(self.of.about());
        Ok(Plan { title: "Redeem a claim", effects, profile: self.of.profile, split: None, spends, paid: None, records, nonce: 0, signs: vec![signs] })
    }
}

impl Hand {
    pub fn plan(&self, pins: &Pins, keys: &NoteKeys) -> Result<Plan, String> {
        self.of.terms()?;
        let (at, leg_) = (self.of.scope(pins)?, self.leg as usize);
        if self.amount.0 == 0 {
            return Err("a payment of nothing".into());
        }
        let (owned, place) = self.of.pick(&self.of.mine(keys, &at), leg_, self.amount.0)?;
        let nf = keys.nullifier(&owned.note.commitment(), u64::from(place), &at);
        let m = keys.secret(b"claims/pay", &[&nf, &self.amount.0.to_le_bytes(), &self.to.0]);
        let change = keys.at(u64::from_le_bytes(m[..8].try_into().expect("8 bytes")));
        let (made, records) = becomes(&owned, 0, Some((&address(&self.to.0)?, self.amount.0)), &change, &m)?;
        let salt = spend_salt(&records);
        let spend = Spending::new(at, pay_binding(&at, &salt), &owned, place, &self.of.tree()?, made, 0).ok_or("a note that is not in the tree")?;
        let mut effects = vec![
            effect(Level::Pay, "Pays", format!("{} of \"{}\"", self.amount.0, self.of.legs[leg_])),
            danger("To somebody else", format!("the payment address {}", crate::json::hex(&digest50(b"solana2-wallet/address/v1", &[&self.to.0])[..16]))),
            info("Fee", "none"),
            warn("Everybody sees", "that something was paid in this market: not which leg, how much, by whom or to whom"),
        ];
        effects.extend(self.of.about());
        Ok(Plan { title: "Pay with a claim", effects, profile: self.of.profile, split: None, spends: vec![spend], paid: None, records, nonce: 0, signs: vec![] })
    }
}

record! {
    /// An order in the market's hall, for or of the legs from `first` to `last`.
    #[derive(Clone, Debug)]
    pub struct Order {
        of: Claims,
        sell: bool,
        first: u8,
        last: u8,
        batch: Num,
        /// Its number in the table of prices: hundredths of a set, in most markets.
        limit: Num,
        lots: Num,
        salt: Hex<24>,
        fee: Num,
        /// Who pays for a purchase.
        from: Option<Payer>,
    }
}

impl Order {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let (terms, at) = (self.of.terms()?, self.of.scope(pins)?);
        let m = partition_hall::market(&terms).ok_or("a market whose legs are not traded")?;
        let t = Ticket {
            batch: self.batch.0, limit: self.limit.0, lots: self.lots.0, sell: self.sell, basket: (self.first, self.last), owner: me.public_key.0, salt: self.salt.0,
        };
        let (_, d) = t.open(&m).map_err(|_| "an order that the hall does not take")?;
        let (closes, dead) = m.window(d.batch).ok_or("a batch")?;
        let price = *usize::try_from(self.limit.0).ok().and_then(|l| m.table.get(l)).ok_or("a price")?;
        let names = &self.of.legs[usize::from(self.first)..=usize::from(self.last)];
        let what = names.iter().map(|n| format!("\"{n}\"")).collect::<Vec<_>>().join(" with ");
        let market = short(&self.of.address.0);
        let mut effects = vec![];
        let (title, spends, records, signs, paid) = match (&self.from, self.sell) {
            (None, true) => {
                let l = Leaving { of: &self.of, kind: b"offer", legs: (usize::from(self.first)..=usize::from(self.last)).collect(), amount: d.amount, says: vec![], fee: 0 };
                let (spends, records, _) = l.spends(pins, keys, |salt| offer_binding(&at, &d.commitment(&m), salt))?;
                effects.push(effect(Level::Pay, "Sells up to", format!("{} of {what}", self.lots.0)));
                effects.push(effect(Level::Receive, "For each, at least", sol(price)));
                effects.push(info("What nobody buys at that price", "comes back to you as a note"));
                ("Sell claims", spends, records, vec![], None)
            }
            (Some(from), false) => {
                let out = d.amount.checked_add(self.fee.0).ok_or("an amount")?;
                let (signs, paid) = from.pays(pins, me, keys, out, &short(&ticket::pay_in(&solana_key(&self.of.address.0), &[d], None, t.nonce())), market)?;
                effects.push(effect(Level::Receive, "Buys up to", format!("{} of {what}", self.lots.0)));
                effects.push(effect(Level::Pay, "Costs at most", format!("{}: {} for each. It is held now, and what the prices leave comes back", sol(d.amount), sol(price))));
                effects.push(effect(Level::Pay, "Fee, filled or not", sol(self.fee.0)));
                ("Buy claims", vec![], vec![], signs, paid)
            }
            _ => return Err("an order to buy without who pays, or one to sell with it".into()),
        };
        effects.extend([
            info("Price", format!("one for each leg, the same for everybody in the batch, and together what a set costs, {}. The market makes sets for the orders, or takes them back", sol(terms.q))),
            info("When", format!("the hall's batch {} closes at slot {closes}. If nobody resolves it by slot {dead}, you take back what you paid in", d.batch)),
            warn("Everybody sees", "this order, and this account as whoever takes out what it comes to"),
        ]);
        effects.extend(self.of.about());
        Ok(Plan { title, effects, profile: self.of.profile, split: None, spends, paid, records, nonce: t.nonce(), signs })
    }
}

record! {
    /// So much of a leg.
    #[derive(Clone, Debug)]
    pub struct Part {
        leg: u32,
        amount: Num,
    }
}

record! {
    /// What an order of the hall came to, taken out: lamports into the wallet's first account, and a note of each leg.
    #[derive(Clone, Debug)]
    pub struct Take {
        of: Claims,
        deposit: H32,
        lamports: Num,
        legs: Vec<Part>,
        fee: Num,
        random: H32,
        at: At,
    }
}

impl Take {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        self.of.terms()?;
        let at = self.of.scope(pins)?;
        let of: Vec<(usize, u64)> = self.legs.iter().map(|p| (p.leg as usize, p.amount.0)).collect();
        if of.iter().any(|(l, n)| *l >= self.of.legs.len() || *n == 0) || (of.is_empty() && self.lamports.0 == 0) {
            return Err("nothing, or a leg that the market does not have".into());
        }
        let secret = |what: &[u8], i: usize| keys.secret(what, &[&self.random.0, &self.deposit.0, &[i as u8]]);
        let split = Splitting::new(at, of, |i| keys.at(u64::from_le_bytes(secret(b"claims/address", i)[..8].try_into().expect("8 bytes"))), &secret(b"claims/take", 0))?;
        let (market, to, salt) = (short(&self.of.address.0), holding(&me.public_key.0, 0), take_salt(&self.deposit.0, &split.records));
        let mut effects = vec![];
        let tx = if self.lamports.0 == 0 { step::tx_of(&salt, &[], &[market]) } else { step::tx_of(&salt, &[], &[market, to]) };
        let mut signs = vec![take_digest(&at, &step::wide(&tx), &self.deposit.0)];
        if self.lamports.0 != 0 {
            let gets = self.lamports.0.checked_sub(self.fee.0).filter(|n| *n != 0).ok_or("less than the fee")?;
            signs.push(leg(pins, &me.public_key.0, tx, to, (self.at.nonce.0, self.at.slot.0), int(gets)?, (NATIVE, 0))?);
            effects.push(effect(Level::Receive, "You get", format!("{}, after a fee of {}", sol(gets), sol(self.fee.0))));
        }
        for p in &self.legs {
            effects.push(effect(Level::Receive, "You get", format!("{} of \"{}\", in a note of this wallet", p.amount.0, self.of.legs[p.leg as usize])));
        }
        effects.push(warn("Everybody sees", "how much this order came to, and not where the notes go from here"));
        effects.extend(self.of.about());
        let records = split.records.clone();
        let split = (!split.notes.is_empty()).then_some(split);
        Ok(Plan { title: "Take out what an order came to", effects, profile: self.of.profile, split, spends: vec![], paid: None, records, nonce: 0, signs })
    }
}
