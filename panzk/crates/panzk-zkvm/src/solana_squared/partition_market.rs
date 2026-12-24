// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts whose claims add up: whatever a market comes to, its legs divide one hoard (Lean `PanZk.Zkvm.PartitionMarket`).
//!
//! The account's key is a [`MarketKey`]: a [`Basis`], which says what each leg of a set is paid at each outcome, the price of a set, the rule by which the
//! outcome is read from the states of chains, and until when. A set is one of each leg. The legs are `DRGPOOL5` notes in the account's own tree, each leg an asset of its own
//! ([`leg_asset`]); the port has the hoard, in lamports. A leg of the account is one [`Move`]:
//!
//! * [`Move::Split`]: lamports in, and a note of each leg out;
//! * [`Move::Merge`]: as many of every leg in, and their lamports out, at any time;
//! * [`Move::Pay`]: a note becomes others of the same leg. A receiver does not learn which leg;
//! * [`Move::Resolve`]: anybody shows the states of chains that the key's [`Rule`] is a function of, once, before the deadline ([`super::market_evidence`]). So the outcome is what
//!   those states say, and all receivers come to one (Lean `payout_is_of_state`, `anyone_settles`). A rule can be of signers, whose word is then taken instead;
//! * [`Move::Unwind`]: nobody did, and anybody says so from the deadline on. Each leg is paid an even part;
//! * [`Move::Redeem`]: a note for what its leg is paid at the outcome, with no last slot;
//! * [`Move::Bid`], [`Move::Offer`], [`Move::Clear`], [`Move::Take`] and [`Move::Sweep`]: where the key has a hall, its legs are bought and sold in the
//!   account itself ([`super::partition_hall`]).
//!
//! Several markets move in one transaction when each names what the others do ([`super::portfolio`]): sets split in all of them for one payer, or notes of all of them redeemed for one
//! payee, whole or not at all.
//!
//! The hoard is what the notes are paid at every outcome the market can still have (Lean `hoard_is_claims`): so there is no debt, no margin and
//! nobody to liquidate, a loan's lender and borrower are two legs of its collateral, and an owner that sleeps loses nothing (`every_note_has_an_exit`).
//!
//! **What is seen**: how many sets there are, how many of which leg are merged or redeemed and where to, and that something was paid. Whose notes
//! they were, and what is paid inside the account, is not. Of a split its sets are seen, its notes' commitments and a sealed record of each, which
//! tells whom it is for and nobody else ([`super::partition_split`]); and who paid for it, when an account in the open did.

use std::collections::BTreeMap;

use dreggference_wire::pool_spend::QuadStep;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, Pool5SpendPublic, SparsePool5Tree};
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Address as PayTo;
use dsig_slab::slab_circuit::SlabCircuitProof;
use dsig_solana_wire::ledger_run::Crossing;
use panzk_unimodular_clearing::account::{Deposit, Resolution, Stage};
use panzk_unimodular_clearing::bind::Terms;
use panzk_unimodular_clearing::ticket;

use super::market_evidence::{Seen, Shown, number};
use super::market_rule::{MOST_PATHS, MOST_TIMES, Rule, is_median};
use super::operator::signed_by;
pub use super::partition_key::*;
use super::partition_key::{take, word};
use super::partition_hall::{self, Hall, offer_binding, take_digest, take_salt};
use super::partition_split::{self, evenly};
use super::portfolio::{self, MOST_MARKETS, Part};
use super::routed_nullifiers::{Block, RoutedArchive, closing, cover, spend_from_bytes, spend_to_bytes};
use super::shielded_amm::{LADDER, Opening, Routed, View};
use super::shielded_note::{Hash, NoteRecord, Owned, Spending, scope};
use super::shielded_spend::{Proven, Spend, spend_circuit};
use super::step::{LIMIT, Root, short, wide};
use super::{Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

/// A market's state as its receiver needs it.
#[derive(Clone, Debug)]
pub struct State {
    pub view: View,
    /// Sets made and not given back: until there is an outcome the hoard is so many times `q`.
    pub sets: u64,
    pub outcome: Option<Outcome>,
    /// Where the key has one.
    pub hall: Option<Hall>,
}

impl State {
    pub fn commitment(&self) -> Digest {
        let view: Vec<u8> = self.view.commitment().iter().flat_map(|w| w.to_le_bytes()).collect();
        wide(&short(&digest50(b"solana-squared.partition/v1", &[&view, &self.numbers(), &self.hall.as_ref().map_or(vec![], Hall::committed)])))
    }
}

/// One signer's word: its place in the key, and the number.
#[derive(Clone, Copy, Debug)]
pub struct Word {
    pub signer: u16,
    pub number: u64,
    pub signature: [u8; 64],
}

#[derive(Clone, Debug)]
pub enum Move {
    /// One note of each leg, in order, of `sets` each: its commitment and what tells its owner of it. The proof is that they are that. `with`: the salts of the splits that the
    /// transaction does, this one among them, when there are several.
    Split { sets: u64, notes: Vec<NoteRecord>, proof: Box<SlabCircuitProof>, nonce: u64, opening: Opening, with: Vec<Root> },
    /// One spend of each leg, in order, of `sets` each. `with`: what each market pays in the transaction, this one among them, when several do.
    Merge { sets: u64, spends: Vec<Spend>, payout: Payout, with: Vec<Part> },
    /// `salt`: the transaction's. The spend is bound to it.
    Pay { spend: Box<Spend>, salt: Root },
    Resolve { number: u64, evidence: Evidence },
    Unwind,
    /// Notes of legs, each leg once and in order. `with`: as in [`Move::Merge`].
    Redeem { notes: Vec<Redeemed>, payout: Payout, with: Vec<Part> },
    /// An order to buy, with the lamports it may cost, which whoever pays for the transaction has named (`ticket::pay_in`).
    Bid { deposit: Deposit, terms: Terms, nonce: u64, opening: Opening },
    /// An order to sell, with a spend of a note of each leg of its run.
    Offer { deposit: Deposit, terms: Terms, spends: Vec<Spend>, salt: Root },
    /// A batch of the hall is resolved, by anybody.
    Clear { resolution: Resolution },
    /// A deposit leaves: its lamports, if it has any, to `to` less a fee, and its legs as notes, with a proof that they are those.
    Take { name: Hash, notes: Vec<NoteRecord>, proof: Option<Box<SlabCircuitProof>>, to: Option<(To, u64)>, signature: [u8; 64] },
    /// What the account kept of a leg is paid.
    Sweep { leg: u16, salt: Root },
}

/// So much of a leg's note, for what the leg is paid.
#[derive(Clone, Debug)]
pub struct Redeemed {
    pub leg: u16,
    pub amount: u64,
    pub spend: Spend,
}

/// Why a market comes to a number.
#[derive(Clone, Debug)]
pub enum Evidence {
    /// The states of chains, for every rule but one of signers.
    Shown(Vec<Shown>),
    /// The words of signers, for a rule of these.
    Words(Vec<Word>),
}

/// A leg of such an account.
#[derive(Clone, Debug)]
pub struct MarketLeg {
    pub key: MarketKey,
    pub before: State,
    pub action: Move,
    /// The history of each nullifier the move spends, in order.
    pub routed: Vec<Routed>,
}

/// Check that `spend` takes `amount` of `asset` out of the account's notes; nothing when `amount` is 0, and then no asset is seen.
fn check_spend(s: &Spend, view: &View, scope: &Hash, asset: Hash, amount: u64, binding: Hash, profile: BinZkProfile) -> Result<(), String> {
    if !view.anchors.contains(&s.anchor) {
        return Err("a spend under a root the account does not keep".into());
    }
    let public = Pool5SpendPublic {
        pool_root: s.anchor,
        pool_scope: *scope,
        nf0: s.nullifiers[0],
        nf1: s.nullifiers[1],
        cm_out: s.made,
        pub_asset: if amount == 0 { [0; 32] } else { asset },
        pub_out: amount,
        binding,
    };
    let Proven::Here(proof) = &s.proof else { return Err("a spend that is proved for the program on Solana".into()) };
    crate::checked::slab(spend_circuit(), &public.public_words(), &binding, profile, proof).map_err(|e| format!("a spend of a leg: {e}"))
}

/// Whether the rule says `x` by `evidence`, for a receiver that has `seen` what it has of the chains (Lean `Rule.Says`).
fn says(rule: &Rule, scope: &Hash, x: u64, evidence: &Evidence, here: &Root, seen: &Seen) -> Result<(), String> {
    match (rule, evidence) {
        (Rule::Signers { signers, quorum }, Evidence::Words(words)) => {
            let ok = words.len() >= usize::from(*quorum)
                && words.is_sorted_by(|a, b| a.signer < b.signer)
                && is_median(x, &words.iter().map(|w| w.number).collect::<Vec<_>>())
                && words.iter().all(|w| signers.get(usize::from(w.signer)).is_some_and(|k| signed_by(k, &word_digest(scope, w.number), &w.signature)));
            if ok { Ok(()) } else { Err("not a median of the market's signers".into()) }
        }
        (Rule::Signers { .. }, Evidence::Shown(_)) | (_, Evidence::Words(_)) => Err("evidence of another kind than the market's rule".into()),
        (_, Evidence::Shown(shown)) => match number(rule, shown, here, seen)? == x {
            true => Ok(()),
            false => Err("another number than the states shown say".into()),
        },
    }
}

impl Move {
    fn spends(&self) -> Vec<&Spend> {
        match self {
            Move::Merge { spends, .. } | Move::Offer { spends, .. } => spends.iter().collect(),
            Move::Pay { spend, .. } => vec![spend],
            Move::Redeem { notes, .. } => notes.iter().map(|n| &n.spend).collect(),
            _ => vec![],
        }
    }

    fn nullifiers(&self) -> Vec<Hash> {
        self.spends().iter().flat_map(|s| s.nullifiers).collect()
    }

    fn made(&self) -> Vec<Hash> {
        match self {
            Move::Split { notes, .. } | Move::Take { notes, .. } => notes.iter().map(|n| n.cm).collect(),
            m => m.spends().iter().flat_map(|s| s.made).collect(),
        }
    }

    /// What the move does to the sets, the outcome and the hall at `slot`, its proofs aside, and what it moves in the port (Lean `Step`).
    fn effect(&self, key: &MarketKey, s: &mut State, slot: u64) -> Result<i64, String> {
        let money = |n: u128| i64::try_from(n).ok().filter(|n| *n < LIMIT as i64).ok_or("an amount");
        let of_sets = |m: u64| money(u128::from(m) * u128::from(key.q));
        let hall = |s: &mut State| s.hall.take().zip(partition_hall::market(key)).ok_or("a market without a hall");
        if s.outcome.is_some() && matches!(self, Move::Split { .. } | Move::Resolve { .. } | Move::Unwind | Move::Bid { .. } | Move::Offer { .. } | Move::Clear { .. }) {
            return Err("the market has an outcome".into());
        }
        Ok(match self {
            Move::Split { sets: 0, .. } | Move::Merge { sets: 0, .. } => return Err("nothing".into()),
            Move::Split { sets, .. } => {
                s.sets = s.sets.checked_add(*sets).ok_or("an amount")?;
                of_sets(*sets)?
            }
            Move::Merge { sets, .. } => {
                s.sets = s.sets.saturating_sub(*sets);
                -of_sets(*sets)?
            }
            Move::Pay { .. } => 0,
            Move::Resolve { .. } if slot < key.opens || slot >= key.deadline => return Err("a word outside the market's time".into()),
            Move::Resolve { number, .. } => {
                s.outcome = Some(Outcome::Valid(*number));
                0
            }
            Move::Unwind if slot < key.deadline => return Err("the market's deadline has not come".into()),
            Move::Unwind => {
                s.outcome = Some(Outcome::Failure);
                0
            }
            Move::Redeem { notes, .. } => {
                if notes.is_empty() || !notes.is_sorted_by(|a, b| a.leg < b.leg) {
                    return Err("notes of legs, each leg once".into());
                }
                let mut worth = 0u128;
                for n in notes {
                    let paid = u128::from(n.amount) * u128::from(self::each(key, s, n.leg)?);
                    if paid == 0 {
                        return Err("a leg that is paid nothing".into());
                    }
                    worth += paid;
                }
                -money(worth)?
            }
            Move::Bid { deposit: d, terms: t, .. } | Move::Offer { deposit: d, terms: t, .. } => {
                if t.sell != matches!(self, Move::Offer { .. }) {
                    return Err("an order of the other side".into());
                }
                let (mut h, m) = hall(s)?;
                let (paid, _) = h.pay_in(&m, slot, d, t)?;
                s.hall = Some(h);
                money(paid.into())?
            }
            Move::Clear { resolution } => {
                let (mut h, m) = hall(s)?;
                let sets = h.resolve(&m, slot, resolution)?;
                s.hall = Some(h);
                // The lamports stay in the account: what the orders paid for sets is the hoard's now.
                s.sets = s.sets.checked_add_signed(sets).ok_or("more sets than there are")?;
                0
            }
            Move::Take { name, .. } => {
                let (mut h, m) = hall(s)?;
                let (_, paid, _) = h.leave(&m, slot, name)?;
                s.hall = Some(h);
                -money(paid.into())?
            }
            Move::Sweep { leg, .. } => {
                let each = self::each(key, s, *leg)?;
                let kept = s.hall.as_mut().and_then(|h| h.kept.get_mut(usize::from(*leg))).ok_or("no such leg")?;
                let worth = money(u128::from(std::mem::take(kept)) * u128::from(each))?;
                if worth == 0 {
                    return Err("nothing was kept, or it is paid nothing".into());
                }
                -worth
            }
        })
    }
}

/// What one of leg `leg` is paid at the outcome.
fn each(key: &MarketKey, s: &State, leg: u16) -> Result<u64, String> {
    let pays = key.pays(&s.outcome.ok_or("the market has no outcome")?).ok_or("the market's basis")?;
    pays.get(usize::from(leg)).copied().ok_or("no such leg".into())
}

/// The markets that pay in a transaction and what they do together, when this one, at `at`, pays `gone` and `with` is what the move says of them. The transaction is one opening, so what
/// the others are said to pay they pay, or the ledger's sums are not nothing and it does none of it.
fn together(at: Root, gone: u64, with: &[Part]) -> Option<(Vec<Root>, u64)> {
    if with.is_empty() {
        return Some((vec![at], gone));
    }
    let own = |p: &&Part| p.market == at;
    let once = with.iter().filter(own).count() == 1 && with.iter().find(own)?.gone == gone;
    let all = with.iter().try_fold(0u64, |s, p| s.checked_add(p.gone)).filter(|n| *n < LIMIT)?;
    (once && (2..=MOST_MARKETS).contains(&with.len())).then(|| (with.iter().map(|p| p.market).collect(), all))
}

/// Whether the transaction pays `payout` of what leaves this market, `gone`, and the others of `with`, and does nothing else.
fn paid(tx: &Digest, at: &Key, gone: i64, p: &Payout, with: &[Part]) -> bool {
    let Some((mut keys, all)) = together(short(at), gone.unsigned_abs(), with) else { return false };
    let Some(n) = all.checked_sub(p.fee).filter(|n| *n != 0) else { return false };
    match p.to {
        To::Above(to) => Opening { exits: vec![Crossing::value(to, n)], keys }.opens(tx, &p.salt),
        // The holder of `to` signs the leg by which it takes `n`.
        To::Here(to) => {
            let other = !keys.contains(&to);
            keys.push(to);
            other && Opening { exits: vec![], keys }.opens(tx, &p.salt)
        }
    }
}

impl MarketLeg {
    /// Check the leg that `st` states in the ledger `inst`, for a receiver that has `seen` what it has of the chains. The account's key is compared by the caller.
    pub fn verify(&self, inst: &Root, st: &LegStatement, seen: &Seen, profile: BinZkProfile) -> Result<(), String> {
        let (key, before) = (&self.key, &self.before);
        if !key.sound() || key.hall.is_some() != partition_hall::market(key).is_some() {
            return Err("a market's key".into());
        }
        if before.commitment() != st.before {
            return Err("not the market's state".into());
        }
        let scope = scope(inst, &short(&st.key));
        let mut after = before.clone();
        let moved = self.action.effect(key, &mut after, st.slot)?;
        let mut view = before.view.clone();
        view.advance(key.epoch(st.slot))?;
        match &self.action {
            Move::Split { sets, notes, proof, nonce, opening, with } => {
                let own = split_salt(notes, *nonce);
                let salt = if with.is_empty() { own } else { portfolio::salt(with) };
                if with.len() > MOST_MARKETS || !with.is_empty() && !with.contains(&own) || !opening.opens(&st.tx, &salt) {
                    return Err("notes the transaction does not name".into());
                }
                let cms: Vec<Hash> = notes.iter().map(|n| n.cm).collect();
                partition_split::check(&scope, &evenly(key.basis.legs(), *sets), &cms, proof, profile)?;
            }
            Move::Merge { sets, spends, payout, with } => {
                if spends.len() != key.basis.legs() || !paid(&st.tx, &st.key, moved, payout, with) {
                    return Err("not a set of every leg, or the transaction pays somebody else".into());
                }
                let binding = leave_binding(&scope, b"merge", &[*sets], payout, with);
                spends.iter().enumerate().try_for_each(|(i, s)| check_spend(s, &view, &scope, leg_asset(&scope, i), *sets, binding, profile))?;
            }
            Move::Pay { spend, salt } => {
                if !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, salt) {
                    return Err("the transaction does something else".into());
                }
                check_spend(spend, &view, &scope, [0; 32], 0, pay_binding(&scope, salt), profile)?;
            }
            Move::Resolve { number, evidence } => says(&key.rule, &scope, *number, evidence, inst, seen)?,
            Move::Unwind => {}
            Move::Redeem { notes, payout, with } => {
                if !paid(&st.tx, &st.key, moved, payout, with) {
                    return Err("the transaction pays somebody else".into());
                }
                let binding = redeem_binding(&scope, notes.iter().map(|n| (n.leg, n.amount)), payout, with);
                notes.iter().try_for_each(|n| check_spend(&n.spend, &view, &scope, leg_asset(&scope, usize::from(n.leg)), n.amount, binding, profile))?;
            }
            Move::Bid { deposit, nonce, opening, .. } => {
                if !opening.opens(&st.tx, &short(&ticket::pay_in(&st.key, &[*deposit], None, *nonce))) {
                    return Err("an order the transaction does not name".into());
                }
            }
            Move::Offer { deposit, spends, salt, .. } => {
                let m = partition_hall::market(key).ok_or("a market without a hall")?;
                let (_, legs) = partition_hall::comes_to(&deposit.held(&m).ok_or("a deposit of nothing")?);
                if spends.len() != legs.len() || !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, salt) {
                    return Err("not a spend of each leg, or the transaction does something else".into());
                }
                let binding = offer_binding(&scope, &deposit.commitment(&m), salt);
                spends.iter().zip(&legs).try_for_each(|(s, (leg, n))| check_spend(s, &view, &scope, leg_asset(&scope, *leg), *n, binding, profile))?;
            }
            Move::Clear { .. } => {}
            Move::Take { name, notes, proof, to, signature } => {
                let m = partition_hall::market(key).ok_or("a market without a hall")?;
                let (owner, paid_, legs) = before.hall.clone().ok_or("a market without a hall")?.leave(&m, st.slot, name)?;
                let salt = take_salt(name, notes);
                let right = match to {
                    Some((to, fee)) => paid(&st.tx, &st.key, moved, &Payout { to: *to, fee: *fee, salt }, &[]),
                    None => paid_ == 0 && Opening { exits: vec![], keys: vec![short(&st.key)] }.opens(&st.tx, &salt),
                };
                if !right || !signed_by(&owner, &take_digest(&scope, &st.tx, name), signature) {
                    return Err("the transaction pays somebody else, or the order's owner did not sign it".into());
                }
                let cms: Vec<Hash> = notes.iter().map(|n| n.cm).collect();
                match proof {
                    Some(p) => partition_split::check(&scope, &legs, &cms, p, profile)?,
                    None if legs.is_empty() && cms.is_empty() => {}
                    None => return Err("legs without a proof of their notes".into()),
                }
            }
            Move::Sweep { salt, .. } => {
                let to = key.hall.as_ref().ok_or("a market without a hall")?.rest;
                if !paid(&st.tx, &st.key, moved, &Payout { to: To::Above(to), fee: 0, salt: *salt }, &[]) {
                    return Err("the transaction pays somebody else".into());
                }
            }
        }
        view.spend(&self.action.nullifiers(), &self.routed)?;
        view.add(self.action.made())?;
        view.close();
        if (State { view, ..after }).commitment() != st.after {
            return Err("the market's state after".into());
        }
        // A step ledger states the lamports of every leg, also when there are none.
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || st.deltas.iter().filter(|d| d.asset == NATIVE).map(|d| i128::from(d.delta)).sum::<i128>() != i128::from(moved) {
            return Err("the leg does not move what the sets are worth".into());
        }
        Ok(())
    }
}

/// What each spend of a redemption is bound to: all the notes that are redeemed in it.
fn redeem_binding(scope: &Hash, notes: impl Iterator<Item = (u16, u64)>, p: &Payout, with: &[Part]) -> Hash {
    leave_binding(scope, b"redeem", &notes.flat_map(|(leg, n)| [leg.into(), n]).collect::<Vec<u64>>(), p, with)
}

/// A market as whoever makes its legs holds it. Every note's commitment is public, so anyone can.
#[derive(Clone, Debug)]
pub struct Market {
    pub key: MarketKey,
    scope: Hash,
    tree: SparsePool5Tree,
    leaves: Vec<Hash>,
    pub state: State,
    archive: RoutedArchive,
    /// Its first slot, and the nullifiers in order, each with its epoch.
    born: u64,
    spent: Vec<(Hash, u64)>,
    /// The orders that wait in the hall. Everybody saw them opened.
    opened: BTreeMap<Hash, Terms>,
}

/// A leg made, the market after it, and what its port moves.
pub struct Made {
    pub leg: MarketLeg,
    pub after: Market,
    pub moved: i64,
}

impl Market {
    /// The market made at `slot`, at `address` of the ledger `inst`.
    pub fn new(key: MarketKey, inst: &Root, address: &Root, slot: u64) -> Self {
        let born = key.epoch(slot);
        let mut view = View::new(born);
        view.close();
        let tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).expect("the pool's depth");
        let hall = key.hall.is_some().then(|| Hall::new(key.basis.legs()));
        let state = State { view, sets: 0, outcome: None, hall };
        Market { scope: scope(inst, address), key, tree, leaves: Vec::new(), state, archive: RoutedArchive::starting(LADDER, born), born: slot, spent: Vec::new(), opened: BTreeMap::new() }
    }

    pub fn scope(&self) -> Hash {
        self.scope
    }

    /// A split of `sets`, leg `i` for the address `to(i)`: the notes it makes, before it is proved. `seed` is the payer's fresh randomness.
    pub fn splitting(&self, sets: u64, to: impl Fn(usize) -> PayTo, seed: &Hash) -> Result<Splitting, String> {
        Splitting::new(self.scope, evenly(self.key.basis.legs(), sets), to, seed)
    }

    /// Spend `owned` into `made`, all of its leg, with `out` of it leaving, bound to `binding`.
    fn spend(&self, owned: &Owned, made: [DrgPool5Note; 3], out: u64, binding: Hash, profile: BinZkProfile, seed: Hash) -> Result<Spend, String> {
        let cm = owned.note.commitment();
        let at = self.leaves.iter().position(|l| *l == cm).ok_or("no such note")? as u32;
        Spending::new(self.scope, binding, owned, at, &self.tree, made, out).ok_or("no such note")?.prove(profile, seed)
    }

    /// The number that the market's rule makes of the states `shown`, for whoever has `seen` what it has of the chains, and the move that says so. `here`: the ledger that the market is in.
    pub fn resolve(&self, shown: Vec<Shown>, here: &Root, seen: &Seen) -> Result<Move, String> {
        Ok(Move::Resolve { number: number(&self.key.rule, &shown, here, seen)?, evidence: Evidence::Shown(shown) })
    }

    /// The owner's part of a redemption of `amount` of leg `leg`, and the record of what is left for `change`.
    #[allow(clippy::too_many_arguments)]
    pub fn redeem(&self, owned: &Owned, leg: u16, amount: u64, out: (To, u64), change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let mut all = redeem_together(&[Holding { market: self, at: [0; 4], notes: vec![(*owned, leg, amount)] }], out, change, profile, seed)?;
        all.pop().ok_or_else(|| "nothing".into())
    }

    /// Give back `sets`, of a note of each leg in order, and the records of what is left of them for `change`.
    pub fn merge(&self, owned: &[Owned], sets: u64, (to, fee): (To, u64), change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let seeds: Vec<Hash> = (0..owned.len()).map(|i| digest50(b"solana-squared.partition-merge/v1", &[&seed, &[i as u8]])[..32].try_into().expect("32 bytes")).collect();
        let parts = owned.iter().zip(&seeds).map(|(o, s)| becomes(o, sets, None, change, s)).collect::<Result<Vec<_>, _>>()?;
        let records: Vec<NoteRecord> = parts.iter().flat_map(|p| p.1.clone()).collect();
        let payout = Payout { to, fee, salt: spend_salt(&records) };
        let binding = leave_binding(&self.scope, b"merge", &[sets], &payout, &[]);
        let one = |((o, (made, _)), s): ((&Owned, &([DrgPool5Note; 3], _)), &Hash)| self.spend(o, *made, sets, binding, profile, *s);
        Ok((Move::Merge { sets, spends: owned.iter().zip(&parts).zip(&seeds).map(one).collect::<Result<_, String>>()?, payout, with: vec![] }, records))
    }

    /// Pay `amount` of a note to `to`, and the records of that and of what is left for `change`.
    pub fn pay(&self, owned: &Owned, amount: u64, to: &PayTo, change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let (made, records) = becomes(owned, 0, Some((to, amount)), change, &seed)?;
        let salt = spend_salt(&records);
        Ok((Move::Pay { spend: Box::new(self.spend(owned, made, 0, pay_binding(&self.scope, &salt), profile, seed)?), salt }, records))
    }

    /// The orders that wait in the hall.
    pub fn opened(&self) -> &BTreeMap<Hash, Terms> {
        &self.opened
    }

    /// The owner's part of the order `terms` to sell, whose deposit is `deposit`, of a note of each leg of its run; and the records of what is left of them.
    pub fn offer(&self, owned: &[Owned], deposit: Deposit, terms: Terms, change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let m = partition_hall::market(&self.key).ok_or("a market without a hall")?;
        let seeds: Vec<Hash> = (0..owned.len()).map(|i| digest50(b"solana-squared.partition-offer-seed/v1", &[&seed, &[i as u8]])[..32].try_into().expect("32 bytes")).collect();
        let parts = owned.iter().zip(&seeds).map(|(o, s)| becomes(o, deposit.amount, None, change, s)).collect::<Result<Vec<_>, _>>()?;
        let records: Vec<NoteRecord> = parts.iter().flat_map(|p| p.1.clone()).collect();
        let salt = spend_salt(&records);
        let binding = offer_binding(&self.scope, &deposit.commitment(&m), &salt);
        let one = |((o, (made, _)), s): ((&Owned, &([DrgPool5Note; 3], _)), &Hash)| self.spend(o, *made, deposit.amount, binding, profile, *s);
        let spends = owned.iter().zip(&parts).zip(&seeds).map(one).collect::<Result<_, String>>()?;
        Ok((Move::Offer { deposit, terms, spends, salt }, records))
    }

    /// The clearing of batch `batch` of the hall, with all that wait for it.
    pub fn clearing(&self, batch: u64) -> Result<Resolution, String> {
        let (h, m) = self.state.hall.as_ref().zip(partition_hall::market(&self.key)).ok_or("a market without a hall")?;
        let opened = self.opened.iter().filter(|(_, t)| t.batch == batch).map(|(n, t)| (*n, *t)).collect();
        h.book.clear(&m, batch, &opened).map_err(|e| format!("the market's hall: {e:?}"))
    }

    /// What the deposit `name` comes to at `slot`: its owner's key, lamports, and so much of each leg.
    pub fn comes_to(&self, name: &Hash, slot: u64) -> Result<(Hash, u64, Vec<(usize, u64)>), String> {
        let m = partition_hall::market(&self.key).ok_or("a market without a hall")?;
        self.state.hall.clone().ok_or("a market without a hall")?.leave(&m, slot, name)
    }

    /// The leg of `action` at `slot`, and the market after it.
    pub fn leg(&self, action: Move, slot: u64) -> Result<Made, String> {
        let mut after = self.clone();
        let moved = action.effect(&self.key, &mut after.state, slot)?;
        match &action {
            Move::Bid { deposit, terms, .. } | Move::Offer { deposit, terms, .. } => {
                let m = partition_hall::market(&self.key).ok_or("a market without a hall")?;
                after.opened.insert(deposit.commitment(&m), *terms);
            }
            _ => {}
        }
        // Those that wait have their orders here, and nothing else does.
        if let Some(h) = &after.state.hall {
            after.opened.retain(|n, _| h.book.entry(n).is_some_and(|e| e.stage == Stage::Waiting));
        }
        let epoch = self.key.epoch(slot);
        let mut blocks: Vec<Block> = closing(LADDER.levels, self.state.view.nullifiers.epoch(), epoch);
        after.state.view.advance(epoch)?;
        after.archive.advance_to(epoch);
        let (born, now) = (after.state.view.nullifiers.start(), after.state.view.nullifiers.epoch());
        let mut routed = Vec::new();
        for nf in action.nullifiers() {
            let tx = after.archive.spend(&nf, born, now).ok_or("a note spent before")?;
            blocks.extend(cover(LADDER.levels, tx.born, tx.horizon));
            let inserts = after.archive.insert(&tx).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            let r = Routed { tx, inserts };
            after.state.view.spend(&[nf], std::slice::from_ref(&r))?;
            after.spent.push((nf, epoch));
            routed.push(r);
        }
        let made = action.made();
        after.state.view.add(made.iter().copied())?;
        made.iter().try_for_each(|c| after.tree.insert(*c).map(|_| ()).ok_or("a note the tree does not take"))?;
        after.leaves.extend(made);
        after.state.view.close();
        let part = View { nullifiers: self.state.view.nullifiers.prune(&blocks), ..self.state.view.clone() };
        let name = match &action {
            Move::Bid { deposit, .. } | Move::Offer { deposit, .. } => partition_hall::market(&self.key).map(|m| deposit.commitment(&m)),
            Move::Take { name, .. } => Some(*name),
            _ => None,
        };
        let hall = self.state.hall.as_ref().zip(after.state.hall.as_ref()).map(|(h, after)| h.part(name, after));
        let leg = MarketLeg { key: self.key.clone(), before: State { view: part, sets: self.state.sets, outcome: self.state.outcome, hall }, action, routed };
        Ok(Made { leg, after, moved })
    }
}

/// What an owner redeems in one market, which is at `at`: notes, each with its leg and how much of it, the legs in order.
pub struct Holding<'a> {
    pub market: &'a Market,
    pub at: Root,
    pub notes: Vec<(Owned, u16, u64)>,
}

/// The owner's part of a transaction that redeems notes in all of `of` for one payee, whole or not at all (Lean `portfolio_settles`): each market's move, and the records of what is left
/// of its notes for `change`. Notes of legs that are paid nothing have no place in it.
pub fn redeem_together(of: &[Holding<'_>], (to, fee): (To, u64), change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<Vec<(Move, Vec<NoteRecord>)>, String> {
    let seeds = |m: usize, i: usize| -> Hash { digest50(b"solana-squared.partition-redeem/v1", &[&seed, &[m as u8, i as u8]])[..32].try_into().expect("32 bytes") };
    let left = of.iter().enumerate().map(|(m, h)| h.notes.iter().enumerate().map(|(i, (o, _, n))| becomes(o, *n, None, change, &seeds(m, i))).collect::<Result<Vec<_>, _>>());
    let left = left.collect::<Result<Vec<_>, _>>()?;
    let records: Vec<Vec<NoteRecord>> = left.iter().map(|m| m.iter().flat_map(|p| p.1.clone()).collect()).collect();
    let payout = Payout { to, fee, salt: spend_salt(&records.concat()) };
    let gone = |h: &Holding<'_>| {
        let pays = h.market.key.pays(&h.market.state.outcome.ok_or("the market has no outcome")?).ok_or("the market's basis")?;
        let worth = h.notes.iter().try_fold(0u128, |s, (_, leg, n)| Some(s + u128::from(*n) * u128::from(*pays.get(usize::from(*leg))?)));
        Ok::<_, String>(Part { market: h.at, gone: u64::try_from(worth.ok_or("no such leg")?).map_err(|_| "an amount")? })
    };
    let with = if of.len() == 1 { vec![] } else { of.iter().map(gone).collect::<Result<Vec<_>, _>>()? };
    let one = |(m, (h, (left, records))): (usize, (&Holding<'_>, (Vec<([DrgPool5Note; 3], Vec<NoteRecord>)>, Vec<NoteRecord>)))| {
        let binding = redeem_binding(&h.market.scope, h.notes.iter().map(|(_, leg, n)| (*leg, *n)), &payout, &with);
        let notes = h.notes.iter().zip(left).enumerate().map(|(i, ((o, leg, n), (made, _)))| {
            Ok(Redeemed { leg: *leg, amount: *n, spend: h.market.spend(o, made, *n, binding, profile, seeds(m, i))? })
        });
        Ok((Move::Redeem { notes: notes.collect::<Result<_, String>>()?, payout, with: with.clone() }, records))
    };
    of.iter().zip(left.into_iter().zip(records)).enumerate().map(one).collect()
}

/// The path of a note, for whoever proves elsewhere.
impl Market {
    pub fn opening(&self, cm: &Hash) -> Option<(Vec<QuadStep>, Hash)> {
        self.tree.opening(self.leaves.iter().position(|l| l == cm)? as u32)
    }

    /// Every note's commitment, in order.
    pub fn leaves(&self) -> &[Hash] {
        &self.leaves
    }

    /// Every nullifier, in order, each with its epoch.
    pub fn spent(&self) -> &[(Hash, u64)] {
        &self.spent
    }

    /// The market's public history. Whoever reads it compares the commitment with the ledger's.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.born.to_le_bytes().to_vec();
        b.extend(self.state.numbers());
        b.extend(self.state.view.nullifiers.epoch().to_le_bytes());
        for l in [&self.leaves, &self.state.view.anchors] {
            b.extend((l.len() as u64).to_le_bytes());
            b.extend(l.as_flattened());
        }
        b.extend((self.spent.len() as u64).to_le_bytes());
        self.spent.iter().for_each(|(n, e)| b.extend([&n[..], &e.to_le_bytes()].concat()));
        put(&mut b, &self.state.hall.as_ref().map_or(vec![], Hall::to_bytes));
        b.extend((self.opened.len() as u64).to_le_bytes());
        for (n, t) in &self.opened {
            b.extend(n);
            partition_hall::put_terms(&mut b, t);
        }
        b
    }

    /// Read [`Self::to_bytes`] of the market under `key` at `address` of the ledger `inst`.
    pub fn from_bytes(key: MarketKey, inst: &Root, address: &Root, mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        let mut m = Market::new(key, inst, address, word(b)?);
        (m.state.sets, m.state.outcome) = State::read_numbers(b)?;
        let epoch = word(b)?;
        let hashes = |b: &mut &[u8]| (0..word(b)?).map(|_| take(b)).collect::<Option<Vec<Hash>>>();
        let (leaves, anchors) = (hashes(b)?, hashes(b)?);
        let spent = (0..word(b)?).map(|_| Some((take(b)?, word(b)?))).collect::<Option<Vec<(Hash, u64)>>>()?;
        m.state.view.add(leaves.iter().copied()).ok()?;
        leaves.iter().try_for_each(|c| m.tree.insert(*c).map(|_| ()))?;
        let first = m.state.view.nullifiers.start();
        for (nf, at) in &spent {
            m.state.view.advance(*at).ok()?;
            m.archive.advance_to(*at);
            let tx = m.archive.spend(nf, first, *at)?;
            let inserts = m.archive.insert(&tx).ok()?;
            m.state.view.spend(&[*nf], &[Routed { tx, inserts }]).ok()?;
        }
        m.state.view.advance(epoch).ok()?;
        m.archive.advance_to(epoch);
        m.state.view.anchors = anchors;
        (m.leaves, m.spent) = (leaves, spent);
        m.state.hall = read_hall(&m.key, part(b)?)?;
        m.opened = (0..word(b)?).map(|_| Some((take(b)?, partition_hall::read_terms(b)?))).collect::<Option<_>>()?;
        b.is_empty().then_some(m)
    }
}

// --- Bytes ---

impl State {
    /// The sets and the outcome, as the commitment has them.
    fn numbers(&self) -> Vec<u8> {
        let (kind, x) = match self.outcome {
            None => (0u64, 0),
            Some(Outcome::Valid(x)) => (1, x),
            Some(Outcome::Failure) => (2, 0),
        };
        [self.sets, kind, x].map(u64::to_le_bytes).concat()
    }

    fn read_numbers(b: &mut &[u8]) -> Option<(u64, Option<Outcome>)> {
        let sets = word(b)?;
        let outcome = match (word(b)?, word(b)?) {
            (0, 0) => None,
            (1, x) => Some(Outcome::Valid(x)),
            (2, 0) => Some(Outcome::Failure),
            _ => return None,
        };
        Some((sets, outcome))
    }
}

fn put(b: &mut Vec<u8>, part: &[u8]) {
    b.extend((part.len() as u64).to_le_bytes());
    b.extend(part);
}

fn part<'a>(b: &mut &'a [u8]) -> Option<&'a [u8]> {
    let n = usize::try_from(word(b)?).ok()?;
    let (x, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(x)
}

fn read_hall(key: &MarketKey, b: &[u8]) -> Option<Option<Hall>> {
    match partition_hall::market(key) {
        Some(m) => Hall::from_bytes(&m, b).map(Some),
        None => b.is_empty().then_some(None),
    }
}

fn put_payout(b: &mut Vec<u8>, p: &Payout) {
    let (way, to) = match p.to {
        To::Above(k) => (0u8, k),
        To::Here(k) => (1, k),
    };
    b.push(way);
    to.iter().chain([&p.fee]).chain(&p.salt).for_each(|w| b.extend(w.to_le_bytes()));
}

fn put_record(b: &mut Vec<u8>, n: &NoteRecord) {
    b.extend([&n.cm[..], &n.body, &n.kem[..]].concat());
}

fn read_record(b: &mut &[u8]) -> Option<NoteRecord> {
    Some(NoteRecord { cm: take(b)?, body: take(b)?, kem: Box::new(take(b)?) })
}

fn read_root(b: &mut &[u8]) -> Option<Root> {
    Some([word(b)?, word(b)?, word(b)?, word(b)?])
}

fn read_payout(b: &mut &[u8]) -> Option<Payout> {
    let to = match (take::<1>(b)?[0], read_root(b)?) {
        (0, k) => To::Above(k),
        (1, k) => To::Here(k),
        _ => return None,
    };
    Some(Payout { to, fee: word(b)?, salt: read_root(b)? })
}

fn put_parts(b: &mut Vec<u8>, with: &[Part]) {
    b.push(with.len() as u8);
    with.iter().flat_map(|w| w.market.into_iter().chain([w.gone])).for_each(|w| b.extend(w.to_le_bytes()));
}

/// How many parts follow.
fn some_parts(b: &mut &[u8]) -> Option<u8> {
    take::<1>(b).map(|n| n[0]).filter(|n| usize::from(*n) <= MOST_MARKETS)
}

fn read_parts(b: &mut &[u8]) -> Option<Vec<Part>> {
    (0..some_parts(b)?).map(|_| Some(Part { market: read_root(b)?, gone: word(b)? })).collect()
}

impl Move {
    fn write(&self, b: &mut Vec<u8>) {
        match self {
            Move::Split { sets, notes, proof, nonce, opening, with } => {
                b.push(0);
                b.push(with.len() as u8);
                with.iter().flatten().for_each(|w| b.extend(w.to_le_bytes()));
                b.extend([*sets, *nonce, notes.len() as u64, opening.keys.len() as u64].map(u64::to_le_bytes).as_flattened());
                notes.iter().for_each(|n| put_record(b, n));
                opening.keys.iter().flatten().for_each(|w| b.extend(w.to_le_bytes()));
                put(b, &proof.to_bytes());
            }
            Move::Merge { sets, spends, payout, with } => {
                b.push(1);
                put_parts(b, with);
                b.extend([*sets, spends.len() as u64].map(u64::to_le_bytes).as_flattened());
                spends.iter().for_each(|s| put(b, &s.to_bytes()));
                put_payout(b, payout);
            }
            Move::Pay { spend, salt } => {
                b.push(2);
                put(b, &spend.to_bytes());
                salt.iter().for_each(|w| b.extend(w.to_le_bytes()));
            }
            Move::Resolve { number, evidence: Evidence::Words(words) } => {
                b.push(3);
                b.extend([*number, words.len() as u64].map(u64::to_le_bytes).as_flattened());
                words.iter().for_each(|w| b.extend([&w.signer.to_le_bytes()[..], &w.number.to_le_bytes(), &w.signature].concat()));
            }
            Move::Resolve { number, evidence: Evidence::Shown(shown) } => {
                b.push(11);
                b.extend([*number, shown.len() as u64].map(u64::to_le_bytes).as_flattened());
                shown.iter().for_each(|s| s.write(b));
            }
            Move::Unwind => b.push(4),
            Move::Redeem { notes, payout, with } => {
                b.push(5);
                put_parts(b, with);
                b.push(notes.len() as u8);
                for n in notes {
                    b.extend([u64::from(n.leg), n.amount].map(u64::to_le_bytes).as_flattened());
                    put(b, &n.spend.to_bytes());
                }
                put_payout(b, payout);
            }
            Move::Bid { deposit, terms, nonce, opening } => {
                b.push(6);
                partition_hall::put_deposit(b, deposit);
                partition_hall::put_terms(b, terms);
                b.extend([*nonce, opening.keys.len() as u64].map(u64::to_le_bytes).as_flattened());
                opening.keys.iter().flatten().for_each(|w| b.extend(w.to_le_bytes()));
            }
            Move::Offer { deposit, terms, spends, salt } => {
                b.push(7);
                partition_hall::put_deposit(b, deposit);
                partition_hall::put_terms(b, terms);
                salt.iter().chain([&(spends.len() as u64)]).for_each(|w| b.extend(w.to_le_bytes()));
                spends.iter().for_each(|s| put(b, &s.to_bytes()));
            }
            Move::Clear { resolution } => {
                b.push(8);
                partition_hall::put_resolution(b, resolution);
            }
            Move::Take { name, notes, proof, to, signature } => {
                b.push(9);
                b.extend([&name[..], signature].concat());
                b.extend((notes.len() as u64).to_le_bytes());
                notes.iter().for_each(|n| put_record(b, n));
                put(b, &proof.as_ref().map_or(vec![], |p| p.to_bytes()));
                b.push(u8::from(to.is_some()));
                if let Some((to, fee)) = to {
                    put_payout(b, &Payout { to: *to, fee: *fee, salt: [0; 4] });
                }
            }
            Move::Sweep { leg, salt } => {
                b.push(10);
                salt.iter().chain([&u64::from(*leg)]).for_each(|w| b.extend(w.to_le_bytes()));
            }
        }
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let spend = |b: &mut &[u8]| Spend::from_bytes(part(b)?).map(Box::new);
        let few = |n: u64| (n <= 2 * MAX_LEGS as u64).then_some(n);
        Some(match take::<1>(b)?[0] {
            0 => {
                let with = (0..some_parts(b)?).map(|_| read_root(b)).collect::<Option<_>>()?;
                let (sets, nonce, n, keys) = (word(b)?, word(b)?, few(word(b)?)?, few(word(b)?)?);
                let notes = (0..n).map(|_| read_record(b)).collect::<Option<_>>()?;
                let keys = (0..keys).map(|_| read_root(b)).collect::<Option<_>>()?;
                Move::Split { sets, notes, proof: Box::new(SlabCircuitProof::from_bytes(part(b)?)?), nonce, opening: Opening { exits: vec![], keys }, with }
            }
            1 => {
                let with = read_parts(b)?;
                let (sets, n) = (word(b)?, few(word(b)?)?);
                let spends = (0..n).map(|_| spend(b).map(|s| *s)).collect::<Option<_>>()?;
                Move::Merge { sets, spends, payout: read_payout(b)?, with }
            }
            2 => Move::Pay { spend: spend(b)?, salt: read_root(b)? },
            3 => {
                let (number, n) = (word(b)?, few(word(b)?)?);
                let one = |b: &mut &[u8]| Some(Word { signer: u16::from_le_bytes(take(b)?), number: word(b)?, signature: take(b)? });
                Move::Resolve { number, evidence: Evidence::Words((0..n).map(|_| one(b)).collect::<Option<_>>()?) }
            }
            4 => Move::Unwind,
            5 => {
                let (with, n) = (read_parts(b)?, few(take::<1>(b)?[0].into())?);
                let one = |b: &mut &[u8]| Some(Redeemed { leg: u16::try_from(word(b)?).ok()?, amount: word(b)?, spend: *spend(b)? });
                Move::Redeem { notes: (0..n).map(|_| one(b)).collect::<Option<_>>()?, payout: read_payout(b)?, with }
            }
            6 => {
                let (deposit, terms, nonce, keys) = (partition_hall::read_deposit(b)?, partition_hall::read_terms(b)?, word(b)?, few(word(b)?)?);
                Move::Bid { deposit, terms, nonce, opening: Opening { exits: vec![], keys: (0..keys).map(|_| read_root(b)).collect::<Option<_>>()? } }
            }
            7 => {
                let (deposit, terms, salt, n) = (partition_hall::read_deposit(b)?, partition_hall::read_terms(b)?, read_root(b)?, few(word(b)?)?);
                Move::Offer { deposit, terms, spends: (0..n).map(|_| spend(b).map(|s| *s)).collect::<Option<_>>()?, salt }
            }
            8 => Move::Clear { resolution: partition_hall::read_resolution(b)? },
            9 => {
                let (name, signature, n) = (take(b)?, take(b)?, few(word(b)?)?);
                let notes = (0..n).map(|_| read_record(b)).collect::<Option<_>>()?;
                let proof = match part(b)? {
                    [] => None,
                    p => Some(Box::new(SlabCircuitProof::from_bytes(p)?)),
                };
                let to = match take::<1>(b)? {
                    [0] => None,
                    [1] => read_payout(b).map(|p| Some((p.to, p.fee)))?,
                    _ => return None,
                };
                Move::Take { name, notes, proof, to, signature }
            }
            10 => Move::Sweep { salt: read_root(b)?, leg: u16::try_from(word(b)?).ok()? },
            11 => {
                let (number, n) = (word(b)?, word(b).filter(|n| *n <= u64::from(MOST_TIMES) * MOST_PATHS as u64)?);
                Move::Resolve { number, evidence: Evidence::Shown((0..n).map(|_| Shown::read(b)).collect::<Option<_>>()?) }
            }
            _ => return None,
        })
    }
}

impl MarketLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.key.to_bytes();
        b.extend(self.before.numbers());
        put(&mut b, &self.before.view.to_bytes());
        put(&mut b, &self.before.hall.as_ref().map_or(vec![], Hall::to_bytes));
        self.action.write(&mut b);
        b.extend((self.routed.len() as u64).to_le_bytes());
        self.routed.iter().for_each(|r| put(&mut b, &spend_to_bytes(&r.tx, &r.inserts)));
        b
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        let key = MarketKey::read(b)?;
        let (sets, outcome) = State::read_numbers(b)?;
        let view = View::from_bytes(part(b)?)?;
        let before = State { view, sets, outcome, hall: read_hall(&key, part(b)?)? };
        let action = Move::read(b)?;
        let n = word(b).filter(|n| *n <= 2 * MAX_LEGS as u64)?;
        let routed = (0..n).map(|_| spend_from_bytes(part(b)?).map(|(tx, inserts)| Routed { tx, inserts })).collect::<Option<_>>()?;
        b.is_empty().then_some(MarketLeg { key, before, action, routed })
    }
}

#[cfg(test)]
#[path = "partition_market_tests.rs"]
mod tests;
