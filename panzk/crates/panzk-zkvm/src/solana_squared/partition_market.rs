// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts whose claims add up: whatever a market comes to, its legs divide one hoard (Lean `PanZk.Zkvm.PartitionMarket`).
//!
//! The account's key is a [`MarketKey`]: a [`Basis`], which says what each leg of a set is paid at each outcome, the price of a set, who says the
//! outcome, and until when. A set is one of each leg. The legs are `DRGPOOL5` notes in the account's own tree, each leg an asset of its own
//! ([`leg_asset`]); the port has the hoard, in lamports. A leg of the account is one [`Move`]:
//!
//! * [`Move::Split`]: lamports in, and a note of each leg out;
//! * [`Move::Merge`]: as many of every leg in, and their lamports out, at any time;
//! * [`Move::Pay`]: a note becomes others of the same leg. A receiver does not learn which leg;
//! * [`Move::Resolve`]: a median of the key's signers says the number, once, before the deadline;
//! * [`Move::Unwind`]: nobody did, and anybody says so from the deadline on. Each leg is paid an even part;
//! * [`Move::Redeem`]: a note for what its leg is paid at the outcome, with no last slot.
//!
//! The hoard is what the notes are paid at every outcome the market can still have (Lean `hoard_is_claims`): so there is no debt, no margin and
//! nobody to liquidate, a loan's lender and borrower are two legs of its collateral, and an owner that sleeps loses nothing (`every_note_has_an_exit`).
//!
//! **What is seen**: how many sets there are, how many of which leg are merged or redeemed and where to, and that something was paid. Whose notes
//! they were, and what is paid inside the account, is not. The notes of a split are seen when they are made.

use dreggference_wire::pool_spend::QuadStep;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, Pool5SpendPublic, SparsePool5Tree};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::turboshake256;
use dsig_slab::slab_circuit::verify_slab_circuit;
use dsig_solana_wire::ledger_run::Crossing;

use super::evidence::Address;
use super::operator::signed_by;
use super::routed_nullifiers::{Block, RoutedArchive, closing, cover};
use super::shielded_amm::{LADDER, Opening, Routed, View, shield_salt};
use super::shielded_note::{Hash, Owned, Spending, scope};
use super::shielded_spend::{Spend, spend_circuit};
use super::step::{LIMIT, Root, short, wide};
use super::{Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

/// Legs a market may have.
pub const MAX_LEGS: usize = 32;
/// The most a spline's degree may be.
pub const MAX_DEGREE: u32 = 4;

/// What each leg of a set is paid, for the number the market comes to: the steps of a path that rises from nothing to the price of the set
/// (Lean `Basis.ofCumulative`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Basis {
    /// One leg for each range between rising `cuts`, which has all (Lean `ranges`).
    Ranges { cuts: Vec<u64> },
    /// The number is a value, paid out from the bottom up: each leg has what of it is between two points of `attach`, and the last what is
    /// left of the set (Lean `tranches`).
    Tranches { attach: Vec<u64> },
    /// A set is collateral, and the number what `unit` atoms of it are worth. Each leg is owed up to its sum of `owed`, the first leg first, and the
    /// last, the borrower's, has the rest (Lean `waterfall`).
    Waterfall { unit: u64, owed: Vec<u64> },
    /// Bumps of degree `degree` over `cells` cells of `width`: a forecast (Lean `spline`).
    Spline { cells: u32, width: u64, degree: u32 },
    /// The first leg when the number is 0, and otherwise the second (Lean `escrow`).
    Escrow,
}

/// Lean `bumps`: the splines of degree `d` that are not zero at `r` in a cell of width `h`, over the denominator [`mass`].
fn bumps(h: u128, r: u128, d: u32) -> Option<Vec<u128>> {
    let mut w = vec![1u128];
    for n in 0..u128::from(d) {
        let mut next = vec![0u128; w.len() + 1];
        for (i, x) in w.iter().enumerate() {
            let left = ((i as u128 + 1) * h - r).checked_mul(*x)?;
            let right = (r + (n - i as u128) * h).checked_mul(*x)?;
            next[i] = next[i].checked_add(left)?;
            next[i + 1] = next[i + 1].checked_add(right)?;
        }
        w = next;
    }
    Some(w)
}

/// Lean `mass`: `d! h^d`.
fn mass(h: u128, d: u32) -> Option<u128> {
    (1..=u128::from(d)).try_fold(1u128, |m, i| m.checked_mul(i)?.checked_mul(h))
}

impl Basis {
    pub fn legs(&self) -> usize {
        match self {
            Basis::Ranges { cuts } => cuts.len() + 1,
            Basis::Tranches { attach } => attach.len() + 1,
            Basis::Waterfall { owed, .. } => owed.len() + 1,
            Basis::Spline { cells, degree, .. } => *cells as usize + *degree as usize,
            Basis::Escrow => 2,
        }
    }

    /// Whether every number has a path for sets of `q`.
    pub fn sound(&self, q: u64) -> bool {
        let shape = match self {
            Basis::Ranges { cuts: l } | Basis::Tranches { attach: l } => l.is_sorted(),
            Basis::Waterfall { unit, owed } => *unit != 0 && owed.is_sorted() && owed.iter().all(|d| d.checked_mul(*unit).is_some()),
            Basis::Spline { cells, width, degree } => {
                *cells != 0 && *width != 0 && *degree <= MAX_DEGREE && mass((*width).into(), *degree).and_then(|m| m.checked_mul(q.into())).is_some()
            }
            Basis::Escrow => true,
        };
        shape && (2..=MAX_LEGS).contains(&self.legs())
    }

    /// What each leg of a set of `q` is paid at `x`: `q` together. `None` for a basis that is not [`Self::sound`].
    pub fn pays(&self, q: u64, x: u64) -> Option<Vec<u64>> {
        if !self.sound(q) {
            return None;
        }
        let k = self.legs();
        let one = |leg: usize| (0..k).map(|i| if i == leg { q } else { 0 }).collect();
        // What is paid up to each point before the last leg.
        let path: Vec<u64> = match self {
            Basis::Ranges { cuts } => return Some(one(cuts.iter().filter(|c| **c <= x).count())),
            Basis::Escrow => return Some(one(usize::from(x != 0))),
            Basis::Tranches { attach } => attach.iter().map(|a| (*a).min(x).min(q)).collect(),
            Basis::Waterfall { unit, owed } => owed.iter().map(|d| atoms(q, *unit, *d, x)).collect(),
            Basis::Spline { cells, width, degree } => {
                let cell = (x / width).min(u64::from(*cells) - 1);
                let inside = (x - cell * width).min(*width);
                let (w, all) = (bumps((*width).into(), inside.into(), *degree)?, mass((*width).into(), *degree)?);
                let mut sum = 0u128;
                (0..k - 1).map(|i| {
                    sum += (i as u64).checked_sub(cell).and_then(|j| w.get(j as usize)).copied().unwrap_or(0);
                    (u128::from(q) * sum / all) as u64
                }).collect()
            }
        };
        let ends = path.iter().copied().chain([q]);
        let mut before = 0;
        Some(ends.map(|e| e - std::mem::replace(&mut before, e)).collect())
    }

    fn to_bytes(&self) -> Vec<u8> {
        let (kind, words): (u8, Vec<u64>) = match self {
            Basis::Ranges { cuts } => (0, cuts.clone()),
            Basis::Tranches { attach } => (1, attach.clone()),
            Basis::Waterfall { unit, owed } => (2, [&[*unit], &owed[..]].concat()),
            Basis::Spline { cells, width, degree } => (3, vec![(*cells).into(), *width, (*degree).into()]),
            Basis::Escrow => (4, vec![]),
        };
        std::iter::once(kind).chain((words.len() as u64).to_le_bytes()).chain(words.iter().flat_map(|w| w.to_le_bytes())).collect()
    }
}

/// Lean `atoms`: the atoms of collateral, of `q`, that are worth `debt` when `unit` of them are worth `price`.
fn atoms(q: u64, unit: u64, debt: u64, price: u64) -> u64 {
    match (debt, price) {
        (0, _) => 0,
        (_, 0) => q,
        _ => (u128::from(debt) * u128::from(unit)).div_ceil(price.into()).min(q.into()) as u64,
    }
}

/// Lean `even`: what each of `k` legs is paid when nobody could say.
pub fn even(k: usize, q: u64) -> Vec<u64> {
    let at = |i: usize| (u128::from(q) * i as u128 / k as u128) as u64;
    (0..k).map(|i| at(i + 1) - at(i)).collect()
}

/// What a market is under, for good.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarketKey {
    pub basis: Basis,
    /// Lamports of a set.
    pub q: u64,
    /// Who says the number: a median of at least `quorum` of them (Lean `Rule.median`).
    pub signers: Vec<Address>,
    pub quorum: u16,
    /// The slots in which it is taken: from `opens` on, before `deadline`.
    pub opens: u64,
    pub deadline: u64,
    /// Slots of a nullifier epoch.
    pub epoch_slots: u64,
}

impl MarketKey {
    pub fn digest(&self) -> Digest {
        let n = [self.q, self.quorum.into(), self.opens, self.deadline, self.epoch_slots].map(u64::to_le_bytes).concat();
        digest50(b"solana-squared.vk.partition/v1", &[spend_circuit().digest50(), &self.basis.to_bytes(), &n, self.signers.as_flattened()])
    }

    pub fn sound(&self) -> bool {
        let named = |i: usize| self.signers[..i].contains(&self.signers[i]);
        self.q != 0
            && self.q < LIMIT
            && self.basis.sound(self.q)
            && self.quorum != 0
            && usize::from(self.quorum) <= self.signers.len()
            && !(0..self.signers.len()).any(named)
            && self.epoch_slots != 0
    }

    /// What each leg of a set is paid at `outcome`.
    pub fn pays(&self, outcome: &Outcome) -> Option<Vec<u64>> {
        match outcome {
            Outcome::Valid(x) => self.basis.pays(self.q, *x),
            Outcome::Failure => Some(even(self.basis.legs(), self.q)),
        }
    }

    fn epoch(&self, slot: u64) -> u64 {
        slot / self.epoch_slots.max(1)
    }
}

/// The asset id a note of leg `leg` has, in the market at `scope` (Lean `legAsset`, `leg_asset_names_leg`).
pub fn leg_asset(scope: &Hash, leg: usize) -> Hash {
    let mut id = [0; 32];
    turboshake256(&[&b"DRGLEG/1"[..], scope, &(leg as u64).to_le_bytes()].concat(), 0x1f, &mut id);
    id
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Valid(u64),
    Failure,
}

/// A market's state as its receiver needs it.
#[derive(Clone, Debug)]
pub struct State {
    pub view: View,
    /// Sets made and not given back: until there is an outcome the hoard is so many times `q`.
    pub sets: u64,
    pub outcome: Option<Outcome>,
}

impl State {
    pub fn commitment(&self) -> Digest {
        let (kind, x) = match self.outcome {
            None => (0u64, 0),
            Some(Outcome::Valid(x)) => (1, x),
            Some(Outcome::Failure) => (2, 0),
        };
        let words = [self.sets, kind, x].map(u64::to_le_bytes).concat();
        let view: Vec<u8> = self.view.commitment().iter().flat_map(|w| w.to_le_bytes()).collect();
        wide(&short(&digest50(b"solana-squared.partition/v1", &[&view, &words])))
    }
}

/// Lamports that leave a market, and to whom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payout {
    pub to: Root,
    pub fee: u64,
    /// Of the transaction.
    pub salt: Root,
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
    /// One note of each leg, in order, of `sets` each.
    Split { sets: u64, notes: Vec<DrgPool5Note>, nonce: u64, opening: Opening },
    /// One spend of each leg, in order, of `sets` each.
    Merge { sets: u64, spends: Vec<Spend>, payout: Payout },
    Pay { spend: Box<Spend>, salt: Root },
    Resolve { number: u64, words: Vec<Word> },
    Unwind,
    Redeem { leg: u16, amount: u64, spend: Box<Spend>, payout: Payout },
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

/// What a signer signs to say that the market at `scope` comes to `number`.
pub fn word_digest(scope: &Hash, number: u64) -> Digest {
    digest50(b"solana-squared.partition-word/v1", &[scope, &number.to_le_bytes()])
}

/// What a spend that leaves is bound to: what of it leaves, and to whom.
fn leave_binding(scope: &Hash, kind: &[u8], sets: u64, p: &Payout) -> Hash {
    let to: Vec<u8> = p.to.iter().flat_map(|w| w.to_le_bytes()).collect();
    digest50(b"solana-squared.partition-leave/v1", &[scope, kind, &sets.to_le_bytes(), &to, &p.fee.to_le_bytes()])[..32].try_into().expect("32 bytes")
}

fn pay_binding(scope: &Hash) -> Hash {
    digest50(b"solana-squared.partition-pay/v1", &[scope])[..32].try_into().expect("32 bytes")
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
    verify_slab_circuit(spend_circuit(), &public.public_words(), &binding, profile, Destination::Offchain, &s.proof)
        .map_err(|e| format!("a spend of a leg: {e:?}"))
}

/// Whether `number` is a median of `words`, of enough of the key's signers, each once (Lean `Rule.Says`, `IsMedian`).
fn says(key: &MarketKey, scope: &Hash, number: u64, words: &[Word]) -> bool {
    let n = words.len();
    let few = |c: usize| 2 * c <= n;
    n >= key.quorum.into()
        && words.is_sorted_by(|a, b| a.signer < b.signer)
        && words.iter().any(|w| w.number == number)
        && few(words.iter().filter(|w| w.number < number).count())
        && few(words.iter().filter(|w| w.number > number).count())
        && words.iter().all(|w| key.signers.get(usize::from(w.signer)).is_some_and(|k| signed_by(k, &word_digest(scope, w.number), &w.signature)))
}

impl Move {
    fn spends(&self) -> &[Spend] {
        match self {
            Move::Merge { spends, .. } => spends,
            Move::Pay { spend, .. } | Move::Redeem { spend, .. } => std::slice::from_ref(spend),
            _ => &[],
        }
    }

    fn nullifiers(&self) -> Vec<Hash> {
        self.spends().iter().flat_map(|s| s.nullifiers).collect()
    }

    fn made(&self) -> Vec<Hash> {
        match self {
            Move::Split { notes, .. } => notes.iter().map(DrgPool5Note::commitment).collect(),
            m => m.spends().iter().flat_map(|s| s.made).collect(),
        }
    }

    /// What the move does to the sets, the outcome and the port at `slot`, its proofs aside (Lean `Step`).
    fn effect(&self, key: &MarketKey, s: &State, slot: u64) -> Result<(u64, Option<Outcome>, i64), String> {
        let money = |n: u128| i64::try_from(n).ok().filter(|n| *n < LIMIT as i64).ok_or("an amount");
        let of_sets = |m: u64| money(u128::from(m) * u128::from(key.q));
        Ok(match self {
            Move::Split { .. } if s.outcome.is_some() => return Err("the market has an outcome".into()),
            Move::Split { sets: 0, .. } | Move::Merge { sets: 0, .. } | Move::Redeem { amount: 0, .. } => return Err("nothing".into()),
            Move::Split { sets, .. } => (s.sets.checked_add(*sets).ok_or("an amount")?, None, of_sets(*sets)?),
            Move::Merge { sets, .. } => (s.sets.saturating_sub(*sets), s.outcome, -of_sets(*sets)?),
            Move::Pay { .. } => (s.sets, s.outcome, 0),
            Move::Resolve { .. } | Move::Unwind if s.outcome.is_some() => return Err("the market has an outcome".into()),
            Move::Resolve { number, .. } => {
                if slot < key.opens || slot >= key.deadline {
                    return Err("a word outside the market's time".into());
                }
                (s.sets, Some(Outcome::Valid(*number)), 0)
            }
            Move::Unwind if slot < key.deadline => return Err("the market's deadline has not come".into()),
            Move::Unwind => (s.sets, Some(Outcome::Failure), 0),
            Move::Redeem { leg, amount, .. } => {
                let pays = key.pays(&s.outcome.ok_or("the market has no outcome")?).ok_or("the market's basis")?;
                let each = *pays.get(usize::from(*leg)).ok_or("no such leg")?;
                let worth = money(u128::from(*amount) * u128::from(each))?;
                if worth == 0 {
                    return Err("a leg that is paid nothing".into());
                }
                (s.sets, s.outcome, -worth)
            }
        })
    }
}

/// Whether the transaction pays `payout` of what leaves, `gone`, and does nothing else.
fn paid(tx: &Digest, at: &Key, gone: i64, p: &Payout) -> bool {
    let left = gone.unsigned_abs().checked_sub(p.fee).filter(|n| *n != 0);
    left.is_some_and(|n| Opening { exits: vec![Crossing::value(p.to, n)], keys: vec![short(at)] }.opens(tx, &p.salt))
}

impl MarketLeg {
    /// Check the leg that `st` states in the ledger `inst`. The account's key is compared by the caller.
    pub(super) fn verify(&self, inst: &Root, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        let (key, before) = (&self.key, &self.before);
        if !key.sound() {
            return Err("a market's key".into());
        }
        if before.commitment() != st.before {
            return Err("not the market's state".into());
        }
        let scope = scope(inst, &short(&st.key));
        let (sets, outcome, moved) = self.action.effect(key, before, st.slot)?;
        let mut view = before.view.clone();
        view.advance(key.epoch(st.slot))?;
        match &self.action {
            Move::Split { sets, notes, nonce, opening } => {
                if !opening.opens(&st.tx, &shield_salt(notes, *nonce)) {
                    return Err("notes the transaction does not name".into());
                }
                let whole = notes.len() == key.basis.legs()
                    && notes.iter().enumerate().all(|(i, n)| n.is_standard() && n.asset_id == leg_asset(&scope, i) && n.amount == *sets);
                if !whole {
                    return Err("not a set of every leg".into());
                }
            }
            Move::Merge { sets, spends, payout } => {
                if spends.len() != key.basis.legs() || !paid(&st.tx, &st.key, moved, payout) {
                    return Err("not a set of every leg, or the transaction pays somebody else".into());
                }
                let binding = leave_binding(&scope, b"merge", *sets, payout);
                spends.iter().enumerate().try_for_each(|(i, s)| check_spend(s, &view, &scope, leg_asset(&scope, i), *sets, binding, profile))?;
            }
            Move::Pay { spend, salt } => {
                if !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, salt) {
                    return Err("the transaction does something else".into());
                }
                check_spend(spend, &view, &scope, [0; 32], 0, pay_binding(&scope), profile)?;
            }
            Move::Resolve { number, words } => {
                if !says(key, &scope, *number, words) {
                    return Err("not a median of the market's signers".into());
                }
            }
            Move::Unwind => {}
            Move::Redeem { leg, amount, spend, payout } => {
                if !paid(&st.tx, &st.key, moved, payout) {
                    return Err("the transaction pays somebody else".into());
                }
                let binding = leave_binding(&scope, b"redeem", *amount, payout);
                check_spend(spend, &view, &scope, leg_asset(&scope, usize::from(*leg)), *amount, binding, profile)?;
            }
        }
        view.spend(&self.action.nullifiers(), &self.routed)?;
        view.add(self.action.made())?;
        view.close();
        if (State { view, sets, outcome }).commitment() != st.after {
            return Err("the market's state after".into());
        }
        let deltas: Vec<Delta> = (moved != 0).then_some(Delta { asset: NATIVE, delta: moved }).into_iter().collect();
        if st.deltas != deltas {
            return Err("the leg does not move what the sets are worth".into());
        }
        Ok(())
    }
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
        let state = State { view, sets: 0, outcome: None };
        Market { scope: scope(inst, address), key, tree, leaves: Vec::new(), state, archive: RoutedArchive::starting(LADDER, born) }
    }

    pub fn scope(&self) -> Hash {
        self.scope
    }

    /// The notes of a split of `sets`: leg `i` for `to(i)`, an owner and a salt.
    pub fn set(&self, sets: u64, to: impl Fn(usize) -> (Hash, [u8; 24])) -> Vec<DrgPool5Note> {
        (0..self.key.basis.legs()).map(|i| {
            let (owner, salt) = to(i);
            DrgPool5Note::standard(leg_asset(&self.scope, i), sets, owner, salt)
        }).collect()
    }

    /// Spend `owned` into `made`, all of its leg, with `out` of it leaving, bound to `binding`.
    fn spend(&self, owned: &Owned, made: [DrgPool5Note; 3], out: u64, binding: Hash, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let cm = owned.note.commitment();
        let at = self.leaves.iter().position(|l| *l == cm).ok_or("no such note")? as u32;
        Spending::new(self.scope, binding, owned, at, &self.tree, made, out).ok_or("no such note")?.prove(profile, seed)
    }

    /// What is left of `owned` when `out` leaves it, and two empty notes, under its owner and salts made of `salt`.
    fn change(owned: &Owned, out: u64, salt: [u8; 24]) -> Result<[DrgPool5Note; 3], String> {
        let left = owned.note.amount.checked_sub(out).ok_or("more than the note has")?;
        Ok(std::array::from_fn(|i| {
            let mut s = salt;
            s[0] ^= i as u8;
            DrgPool5Note::standard(owned.note.asset_id, if i == 0 { left } else { 0 }, owned.note.owner_root, s)
        }))
    }

    /// The owner's part of a redemption of `amount` of leg `leg`.
    #[allow(clippy::too_many_arguments)]
    pub fn redeem(&self, owned: &Owned, leg: u16, amount: u64, payout: Payout, salt: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Move, String> {
        let binding = leave_binding(&self.scope, b"redeem", amount, &payout);
        let spend = Box::new(self.spend(owned, Self::change(owned, amount, salt)?, amount, binding, profile, seed)?);
        Ok(Move::Redeem { leg, amount, spend, payout })
    }

    /// Give back `sets`, of a note of each leg in order.
    pub fn merge(&self, owned: &[Owned], sets: u64, payout: Payout, salt: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Move, String> {
        let binding = leave_binding(&self.scope, b"merge", sets, &payout);
        let one = |(i, o): (usize, &Owned)| {
            let (mut salt, mut seed) = (salt, seed);
            salt[1] ^= i as u8;
            seed[0] ^= i as u8;
            self.spend(o, Self::change(o, sets, salt)?, sets, binding, profile, seed)
        };
        Ok(Move::Merge { sets, spends: owned.iter().enumerate().map(one).collect::<Result<_, String>>()?, payout })
    }

    /// Pay `amount` of a note to `to`, an owner and a salt.
    #[allow(clippy::too_many_arguments)]
    pub fn pay(&self, owned: &Owned, amount: u64, to: (Hash, [u8; 24]), change: [u8; 24], salt: Root, profile: BinZkProfile, seed: [u8; 32]) -> Result<Move, String> {
        let [left, none, _] = Self::change(owned, amount, change)?;
        let made = [DrgPool5Note::standard(owned.note.asset_id, amount, to.0, to.1), left, none];
        Ok(Move::Pay { spend: Box::new(self.spend(owned, made, 0, pay_binding(&self.scope), profile, seed)?), salt })
    }

    /// The leg of `action` at `slot`, and the market after it.
    pub fn leg(&self, action: Move, slot: u64) -> Result<Made, String> {
        let (sets, outcome, moved) = action.effect(&self.key, &self.state, slot)?;
        let mut after = self.clone();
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
            routed.push(r);
        }
        let made = action.made();
        after.state.view.add(made.iter().copied())?;
        made.iter().try_for_each(|c| after.tree.insert(*c).map(|_| ()).ok_or("a note the tree does not take"))?;
        after.leaves.extend(made);
        after.state.view.close();
        (after.state.sets, after.state.outcome) = (sets, outcome);
        let part = View { nullifiers: self.state.view.nullifiers.prune(&blocks), ..self.state.view.clone() };
        let leg = MarketLeg { key: self.key.clone(), before: State { view: part, ..self.state.clone() }, action, routed };
        Ok(Made { leg, after, moved })
    }
}

/// The path of a note, for whoever proves elsewhere.
impl Market {
    pub fn opening(&self, cm: &Hash) -> Option<(Vec<QuadStep>, Hash)> {
        self.tree.opening(self.leaves.iter().position(|l| l == cm)? as u32)
    }
}

#[cfg(test)]
#[path = "partition_market_tests.rs"]
mod tests;
