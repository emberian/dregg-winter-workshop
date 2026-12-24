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
//! they were, and what is paid inside the account, is not. Of a split its sets are seen, its notes' commitments and a sealed record of each, which
//! tells whom it is for and nobody else ([`super::partition_split`]); and who paid for it, when an account in the open did.

use dreggference_wire::pool_spend::QuadStep;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, Pool5SpendPublic, SparsePool5Tree};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_realcrypto::mlkem_diversified::Address as PayTo;
use dsig_slab::slab_circuit::{SlabCircuitProof, verify_slab_circuit};
use dsig_solana_wire::ledger_run::Crossing;

use super::operator::signed_by;
pub use super::partition_key::*;
use super::partition_key::{take, word};
use super::partition_split::{self, evenly};
use super::routed_nullifiers::{Block, RoutedArchive, closing, cover, spend_from_bytes, spend_to_bytes};
use super::shielded_amm::{LADDER, Opening, Routed, View};
use super::shielded_note::{Hash, NoteRecord, Owned, Spending, scope};
use super::shielded_spend::{Proven, Spend, spend_circuit};
use super::step::{LIMIT, Root, short, wide};
use super::{Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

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
        let view: Vec<u8> = self.view.commitment().iter().flat_map(|w| w.to_le_bytes()).collect();
        wide(&short(&digest50(b"solana-squared.partition/v1", &[&view, &self.numbers()])))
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
    /// One note of each leg, in order, of `sets` each: its commitment and what tells its owner of it. The proof is that they are that.
    Split { sets: u64, notes: Vec<NoteRecord>, proof: Box<SlabCircuitProof>, nonce: u64, opening: Opening },
    /// One spend of each leg, in order, of `sets` each.
    Merge { sets: u64, spends: Vec<Spend>, payout: Payout },
    /// `salt`: the transaction's. The spend is bound to it.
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
    verify_slab_circuit(spend_circuit(), &public.public_words(), &binding, profile, Destination::Offchain, proof)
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
            Move::Split { notes, .. } => notes.iter().map(|n| n.cm).collect(),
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
    let at = short(at);
    left.is_some_and(|n| match p.to {
        To::Above(to) => Opening { exits: vec![Crossing::value(to, n)], keys: vec![at] }.opens(tx, &p.salt),
        // The holder of `to` signs the leg by which it takes `n`.
        To::Here(to) => to != at && Opening { exits: vec![], keys: vec![at, to] }.opens(tx, &p.salt),
    })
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
            Move::Split { sets, notes, proof, nonce, opening } => {
                if !opening.opens(&st.tx, &split_salt(notes, *nonce)) {
                    return Err("notes the transaction does not name".into());
                }
                let cms: Vec<Hash> = notes.iter().map(|n| n.cm).collect();
                partition_split::check(&scope, &evenly(key.basis.legs(), *sets), &cms, proof, profile)?;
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
                check_spend(spend, &view, &scope, [0; 32], 0, pay_binding(&scope, salt), profile)?;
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
    /// Its first slot, and the nullifiers in order, each with its epoch.
    born: u64,
    spent: Vec<(Hash, u64)>,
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
        Market { scope: scope(inst, address), key, tree, leaves: Vec::new(), state, archive: RoutedArchive::starting(LADDER, born), born: slot, spent: Vec::new() }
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

    /// The owner's part of a redemption of `amount` of leg `leg`, and the record of what is left for `change`.
    #[allow(clippy::too_many_arguments)]
    pub fn redeem(&self, owned: &Owned, leg: u16, amount: u64, (to, fee): (To, u64), change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let (made, records) = becomes(owned, amount, None, change, &seed)?;
        let payout = Payout { to, fee, salt: spend_salt(&records) };
        let spend = Box::new(self.spend(owned, made, amount, leave_binding(&self.scope, b"redeem", amount, &payout), profile, seed)?);
        Ok((Move::Redeem { leg, amount, spend, payout }, records))
    }

    /// Give back `sets`, of a note of each leg in order, and the records of what is left of them for `change`.
    pub fn merge(&self, owned: &[Owned], sets: u64, (to, fee): (To, u64), change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let seeds: Vec<Hash> = (0..owned.len()).map(|i| digest50(b"solana-squared.partition-merge/v1", &[&seed, &[i as u8]])[..32].try_into().expect("32 bytes")).collect();
        let parts = owned.iter().zip(&seeds).map(|(o, s)| becomes(o, sets, None, change, s)).collect::<Result<Vec<_>, _>>()?;
        let records: Vec<NoteRecord> = parts.iter().flat_map(|p| p.1.clone()).collect();
        let payout = Payout { to, fee, salt: spend_salt(&records) };
        let binding = leave_binding(&self.scope, b"merge", sets, &payout);
        let one = |((o, (made, _)), s): ((&Owned, &([DrgPool5Note; 3], _)), &Hash)| self.spend(o, *made, sets, binding, profile, *s);
        Ok((Move::Merge { sets, spends: owned.iter().zip(&parts).zip(&seeds).map(one).collect::<Result<_, String>>()?, payout }, records))
    }

    /// Pay `amount` of a note to `to`, and the records of that and of what is left for `change`.
    pub fn pay(&self, owned: &Owned, amount: u64, to: &PayTo, change: &PayTo, profile: BinZkProfile, seed: Hash) -> Result<(Move, Vec<NoteRecord>), String> {
        let (made, records) = becomes(owned, 0, Some((to, amount)), change, &seed)?;
        let salt = spend_salt(&records);
        Ok((Move::Pay { spend: Box::new(self.spend(owned, made, 0, pay_binding(&self.scope, &salt), profile, seed)?), salt }, records))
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
            after.spent.push((nf, epoch));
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

fn put_payout(b: &mut Vec<u8>, p: &Payout) {
    let (way, to) = match p.to {
        To::Above(k) => (0u8, k),
        To::Here(k) => (1, k),
    };
    b.push(way);
    to.iter().chain([&p.fee]).chain(&p.salt).for_each(|w| b.extend(w.to_le_bytes()));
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

impl Move {
    fn write(&self, b: &mut Vec<u8>) {
        match self {
            Move::Split { sets, notes, proof, nonce, opening } => {
                b.push(0);
                b.extend([*sets, *nonce, notes.len() as u64, opening.keys.len() as u64].map(u64::to_le_bytes).as_flattened());
                notes.iter().for_each(|n| b.extend([&n.cm[..], &n.body, &n.kem[..]].concat()));
                opening.keys.iter().flatten().for_each(|w| b.extend(w.to_le_bytes()));
                put(b, &proof.to_bytes());
            }
            Move::Merge { sets, spends, payout } => {
                b.push(1);
                b.extend([*sets, spends.len() as u64].map(u64::to_le_bytes).as_flattened());
                spends.iter().for_each(|s| put(b, &s.to_bytes()));
                put_payout(b, payout);
            }
            Move::Pay { spend, salt } => {
                b.push(2);
                put(b, &spend.to_bytes());
                salt.iter().for_each(|w| b.extend(w.to_le_bytes()));
            }
            Move::Resolve { number, words } => {
                b.push(3);
                b.extend([*number, words.len() as u64].map(u64::to_le_bytes).as_flattened());
                words.iter().for_each(|w| b.extend([&w.signer.to_le_bytes()[..], &w.number.to_le_bytes(), &w.signature].concat()));
            }
            Move::Unwind => b.push(4),
            Move::Redeem { leg, amount, spend, payout } => {
                b.push(5);
                b.extend([u64::from(*leg), *amount].map(u64::to_le_bytes).as_flattened());
                put(b, &spend.to_bytes());
                put_payout(b, payout);
            }
        }
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let spend = |b: &mut &[u8]| Spend::from_bytes(part(b)?).map(Box::new);
        let few = |n: u64| (n <= 2 * MAX_LEGS as u64).then_some(n);
        Some(match take::<1>(b)?[0] {
            0 => {
                let (sets, nonce, n, keys) = (word(b)?, word(b)?, few(word(b)?)?, few(word(b)?)?);
                let note = |b: &mut &[u8]| Some(NoteRecord { cm: take(b)?, body: take(b)?, kem: Box::new(take(b)?) });
                let notes = (0..n).map(|_| note(b)).collect::<Option<_>>()?;
                let keys = (0..keys).map(|_| read_root(b)).collect::<Option<_>>()?;
                Move::Split { sets, notes, proof: Box::new(SlabCircuitProof::from_bytes(part(b)?)?), nonce, opening: Opening { exits: vec![], keys } }
            }
            1 => {
                let (sets, n) = (word(b)?, few(word(b)?)?);
                let spends = (0..n).map(|_| spend(b).map(|s| *s)).collect::<Option<_>>()?;
                Move::Merge { sets, spends, payout: read_payout(b)? }
            }
            2 => Move::Pay { spend: spend(b)?, salt: read_root(b)? },
            3 => {
                let (number, n) = (word(b)?, few(word(b)?)?);
                let one = |b: &mut &[u8]| Some(Word { signer: u16::from_le_bytes(take(b)?), number: word(b)?, signature: take(b)? });
                Move::Resolve { number, words: (0..n).map(|_| one(b)).collect::<Option<_>>()? }
            }
            4 => Move::Unwind,
            5 => Move::Redeem { leg: u16::try_from(word(b)?).ok()?, amount: word(b)?, spend: spend(b)?, payout: read_payout(b)? },
            _ => return None,
        })
    }
}

impl MarketLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.key.to_bytes();
        b.extend(self.before.numbers());
        put(&mut b, &self.before.view.to_bytes());
        self.action.write(&mut b);
        b.extend((self.routed.len() as u64).to_le_bytes());
        self.routed.iter().for_each(|r| put(&mut b, &spend_to_bytes(&r.tx, &r.inserts)));
        b
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        let key = MarketKey::read(b)?;
        let (sets, outcome) = State::read_numbers(b)?;
        let before = State { view: View::from_bytes(part(b)?)?, sets, outcome };
        let action = Move::read(b)?;
        let n = word(b).filter(|n| *n <= 2 * MAX_LEGS as u64)?;
        let routed = (0..n).map(|_| spend_from_bytes(part(b)?).map(|(tx, inserts)| Routed { tx, inserts })).collect::<Option<_>>()?;
        b.is_empty().then_some(MarketLeg { key, before, action, routed })
    }
}

#[cfg(test)]
#[path = "partition_market_tests.rs"]
mod tests;
