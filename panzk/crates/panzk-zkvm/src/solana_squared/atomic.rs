// SPDX-License-Identifier: AGPL-3.0-or-later
//! One step of several people in instances that know nothing of each other: all of it is done or none (Lean `PanZk.Zkvm.CrossInstanceAtomicCommit`).
//!
//! Alice's deed is in one instance and Bo's money in another. Each is moved under a key of the step ([`LaneKey`]) by its owner, and leaves it for the
//! other or goes back, as a chain of arbiters says. An arbiter is any instance that keeps a book ([`book`]). None of these instances reads another's
//! state, none has to be trusted by all, and there is no bridge, no wrapped token and no committee between them.
//!
//! **The agreement** ([`Terms`]) names the parties, the arbiters in their order, the first one's deadline, and for each instance the statement and the stakes from which its word is
//! taken, and how much of the stake it takes ([`Instance`]). Each payer signs all of it. The step's name is its digest, so none of that can be changed afterwards.
//!
//! 1. *Lock.* A payer moves what it gives into an account under the step's key. [`Move::Fund`]
//! 2. *Confirm.* Shown that every party's is there, the account is confirmed. [`Move::Confirm`]
//! 3. *Decide.* Shown that all are confirmed, the first arbiter records a commit before the deadline, or without that a fail from it on. [`BookMove::Decide`]
//! 4. *Endorse.* Each arbiter after it, shown the same outcome of all before it, records it too. A commit it records only shown that all are confirmed.
//! 5. *Take.* Shown one outcome of every arbiter, the account pays: the payee on a commit, and the payer on a fail. [`Move::Take`]
//!
//! **What it takes to be safe.** Every arbiter records one outcome of a step, once. So if one of them is safe, two accounts that paid did so by one outcome, whatever all the
//! other instances did (Lean `one_safe_arbiter_agrees`). An account that is not confirmed pays nobody on a commit. No account has a time of its own at which it gives up: that is how one side pays
//! and the other does not. The price is that every arbiter has to answer (Lean `price`).
//!
//! **A party that stops locks nobody's money, and an arbiter that stops locks everybody's.** The stake in a step's account leaves by [`Move::Take`] alone, which needs the word of every
//! arbiter. An instance that is frozen, abandoned or without a quorum for good never gives one, and then what every party put in stays, in instances that are well too. A frozen vault does not
//! let such an account out either. So agree only on arbiters that will be there. If a party never locks, the first arbiter's deadline passes, anybody has it record the fail, and it goes down the
//! chain. An arbiter that answers with two outcomes is convicted ([`audit`]), and where the parties agreed so ([`Terms::passes_convicted`]) the conviction stands in the place
//! of its word. That gives up nothing: a safe arbiter is never convicted.
//!
//! **A record that comes late locks it too.** What an arbiter said is shown by its certificates one after another, from the statement in the terms on, and nobody takes more than
//! [`line::MOST_STEPS`] of them: 4,096 batches, some 45 hours where one comes every 40 seconds. A deadline further off than that, or an arbiter that answers after it, leaves every sum where it is
//! for good. [`Terms::sound`] does not look at that, and Lean's lines have no greatest length, so `ends` is true of the model and not of this. Agree on a deadline well within it.
//!
//! **When stakes change on the way.** An instance's book has the table of stakes of each epoch ([`BookMove::Table`]), so whoever follows it from the agreement on goes from table to
//! table by certified states alone ([`line`]). A table that signs after its days is not listened to. What is not followed: a table that L1 took up anew because an instance had
//! no quorum for days (`dsig_solana_wire::finality::anew`). Such an arbiter is one that does not answer.
//!
//! These legs are claims that the stakers of an instance check before they sign its batch. L1 does not check them, so they are for vaults whose batches settle by
//! their certificate.

pub mod audit;
pub mod book;
pub mod line;
pub mod wire;

use std::collections::{BTreeMap, BTreeSet};

use audit::{Conviction, in_time, judge};
use book::{Outcome, Path, Record, outcome_key, table_key, table_value};
use line::{Instance, Said, Shown};
use wire::Wire as _;

use super::certified::Weights;
use super::evidence::Address;
use super::operator::signed_by;
use super::step::{Root, narrow, short, wide};
use super::{Asset, Digest, LegStatement, net};
use crate::bushel_host::digest50;

/// Parties of a step, and arbiters, at most.
pub const MOST: usize = 16;

/// Who gives what to whom, in the ledger of the instance with `vault`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Party {
    pub vault: Address,
    pub payer: Address,
    pub payee: Address,
    pub asset: Asset,
    pub amount: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    /// One an instance.
    pub parties: Vec<Party>,
    /// The vaults of the arbiters, in their order. A party's instance may be one.
    pub arbiters: Vec<Address>,
    /// The slot of the first arbiter's ledger from which it commits no more.
    pub deadline: u64,
    /// Whether a conviction of an arbiter does for its word.
    pub passes_convicted: bool,
    /// Every instance named above, once.
    pub instances: Vec<Instance>,
}

impl Terms {
    /// The step's name: of all of it, the shares of stake that count for an instance's word included.
    pub fn id(&self) -> Root {
        short(&digest50(b"solana-squared.atomic-step/v1", &[&self.to_bytes()]))
    }

    pub fn instance(&self, vault: &Address) -> Option<&Instance> {
        self.instances.iter().find(|i| i.vault == *vault)
    }

    /// Whether these are terms at all: parties of different instances, arbiters each once, and of each instance one sound account.
    pub fn sound(&self) -> bool {
        let parties: BTreeSet<_> = self.parties.iter().map(|p| p.vault).collect();
        let arbiters: BTreeSet<_> = self.arbiters.iter().copied().collect();
        let named: BTreeSet<_> = self.instances.iter().map(|i| i.vault).collect();
        let ledgers: BTreeSet<_> = self.instances.iter().map(|i| i.ledger).collect();
        (1..=MOST).contains(&parties.len())
            && parties.len() == self.parties.len()
            && (1..=MOST).contains(&arbiters.len())
            && arbiters.len() == self.arbiters.len()
            && [named.len(), ledgers.len()] == [self.instances.len(); 2]
            && named == parties.union(&arbiters).copied().collect()
            && self.instances.iter().all(Instance::sound)
            && self.parties.iter().all(|p| p.amount > 0 && i64::try_from(p.amount).is_ok())
    }
}

/// What a payer signs of the step `id`. Before it does it looks up what no receipt can show: that each instance's `last` and `table` are its own, and that `ledger` is the
/// ledger of `vault`.
pub fn agreement(id: &Root) -> Digest {
    digest50(b"solana-squared.atomic-agreement/v1", &[&book::bytes(id)])
}

/// Terms with every payer's signature, in the parties' order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Agreed {
    pub terms: Terms,
    pub signatures: Vec<[u8; 64]>,
}

impl Agreed {
    /// The step's name.
    fn check(&self) -> Result<Root, String> {
        let id = self.terms.id();
        let signed = self.terms.parties.iter().zip(&self.signatures).all(|(p, s)| signed_by(&p.payer, &agreement(&id), s));
        if self.terms.sound() && self.signatures.len() == self.terms.parties.len() && signed { Ok(id) } else { Err("not terms that every payer signed".into()) }
    }

    /// That what party `i` gives is under the step's key, and in one of `states`.
    fn holds(&self, id: &Root, i: usize, shown: &Shown, states: &[LaneState]) -> Result<(), String> {
        let p = &self.terms.parties[i];
        let v = shown.check(self.terms.instance(&p.vault).ok_or("no such instance")?).map_err(|e| format!("party {i}: {e}"))?;
        let v = v.as_vk().filter(|v| v.vk == wide(&short(&LaneKey { step: *id, party: i as u32 }.digest()))).ok_or_else(|| format!("party {i}: an account under another key"))?;
        if !states.iter().any(|s| v.commitment == wide(&s.commitment())) || net(&v.port, p.asset) < i128::from(p.amount) {
            return Err(format!("party {i}: what it gives is not there"));
        }
        Ok(())
    }

    fn all_hold(&self, id: &Root, shown: &[Shown], states: &[LaneState]) -> Result<(), String> {
        if shown.len() != self.terms.parties.len() {
            return Err("not every party's account".into());
        }
        shown.iter().enumerate().try_for_each(|(i, s)| self.holds(id, i, s, states))
    }

    /// That the first `words.len()` arbiters say `outcome`.
    fn say(&self, id: &Root, outcome: Outcome, words: &[Word]) -> Result<(), String> {
        for (i, (a, w)) in self.terms.arbiters.iter().zip(words).enumerate() {
            let of = self.terms.instance(a).ok_or("no such instance")?;
            let said = match w {
                Word::Said(s) => s.check(of, id).and_then(|r| {
                    let ok = r.outcome == outcome && (i > 0 || in_time(&r, self.terms.deadline));
                    if ok { Ok(()) } else { Err("another outcome, or one that is not in its time".into()) }
                }),
                Word::Convicted(_) if !self.terms.passes_convicted => Err("the parties did not agree to pass over a convicted arbiter".into()),
                Word::Convicted(c) => judge(of, (i == 0).then_some((id, self.terms.deadline)), c).map(drop),
            };
            said.map_err(|e| format!("arbiter {i}: {e}"))?;
        }
        Ok(())
    }
}

/// What stands for an arbiter's outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Word {
    Said(Box<Said>),
    /// Nothing that it says counts, so any outcome may go on without it.
    Convicted(Box<Conviction>),
}

// --- What a party gives ---

/// The key of an account that holds what party number `party` gives in a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneKey {
    pub step: Root,
    pub party: u32,
}

impl LaneKey {
    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.lane/v1", &[&book::bytes(&self.step), &self.party.to_le_bytes()])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneState {
    Locked,
    Confirmed,
    Done,
}

impl LaneState {
    /// The account's commitment.
    pub fn commitment(&self) -> Root {
        short(&digest50(b"solana-squared.lane-state/v1", &[&[*self as u8]]))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    /// Anybody adds to it.
    Fund,
    /// Anybody confirms it, shown that each party's account is there.
    Confirm { shown: Vec<Shown> },
    /// The payee takes it on a commit, and the payer on a fail.
    Take { outcome: Outcome, words: Vec<Word>, signature: [u8; 64] },
    /// The payer takes what was there beyond that.
    Rest { signature: [u8; 64] },
}

/// A leg of such an account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaneLeg {
    pub key: LaneKey,
    pub before: LaneState,
    /// The step's terms. Funding needs none.
    pub agreed: Option<Agreed>,
    pub action: Move,
}

impl LaneLeg {
    /// Of a leg in the ledger `inst` whose account has this key: `signed` is what its signer signs of `st`.
    pub fn check(&self, inst: &Root, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        let goes = |to: LaneState| {
            if [st.before, st.after] == [self.before, to].map(|s| wide(&s.commitment())) { Ok(()) } else { Err("not the account's states".to_string()) }
        };
        if self.action == Move::Fund {
            goes(self.before)?;
            return if st.deltas.iter().all(|d| d.delta >= 0) { Ok(()) } else { Err("a funding that takes".into()) };
        }
        let agreed = self.agreed.as_ref().ok_or("a move without the step's terms")?;
        let id = agreed.check()?;
        let p = agreed.terms.parties.get(self.key.party as usize).filter(|_| id == self.key.step).ok_or("another step's terms")?;
        if agreed.terms.instance(&p.vault).is_none_or(|i| i.ledger != *inst) {
            return Err("a party of another instance".into());
        }
        let takes = |n: Option<u64>| {
            let moved: i128 = st.deltas.iter().filter(|d| d.asset == p.asset).map(|d| i128::from(d.delta)).sum();
            let others = st.deltas.iter().any(|d| d.asset != p.asset && d.delta != 0);
            if !others && moved <= 0 && n.is_none_or(|n| moved == -i128::from(n)) { Ok(()) } else { Err("not what the account pays".to_string()) }
        };
        let by = |k: &Address, s: &[u8; 64]| if signed_by(k, signed, s) { Ok(()) } else { Err("the signature".to_string()) };
        match &self.action {
            Move::Fund => unreachable!("above"),
            Move::Confirm { shown } => {
                if self.before != LaneState::Locked || st.deltas.iter().any(|d| d.delta != 0) {
                    return Err("nothing to confirm".into());
                }
                goes(LaneState::Confirmed)?;
                agreed.all_hold(&id, shown, &[LaneState::Locked, LaneState::Confirmed])
            }
            Move::Take { outcome, words, signature } => {
                match (outcome, self.before) {
                    (_, LaneState::Done) => return Err("it has paid".into()),
                    (Outcome::Commit, LaneState::Locked) => return Err("a commit of an account that is not confirmed".into()),
                    (Outcome::Commit, _) => (takes(Some(p.amount))?, by(&p.payee, signature)?),
                    // Whatever is there, also where it is too little for the step.
                    (Outcome::Fail, _) => (takes(None)?, by(&p.payer, signature)?),
                };
                goes(LaneState::Done)?;
                if words.len() != agreed.terms.arbiters.len() {
                    return Err("not every arbiter's word".into());
                }
                agreed.say(&id, *outcome, words)
            }
            Move::Rest { signature } => {
                if self.before != LaneState::Done {
                    return Err("it has not paid yet".into());
                }
                goes(LaneState::Done)?;
                takes_any(st)?;
                by(&p.payer, signature)
            }
        }
    }
}

fn takes_any(st: &LegStatement) -> Result<(), String> {
    if st.deltas.iter().all(|d| d.delta <= 0) { Ok(()) } else { Err("a taking that gives".into()) }
}

// --- An instance's book ---

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BookMove {
    /// The table of stakes of `epoch`, as this instance's stakers know it from L1.
    Table { epoch: u64, table: Weights },
    /// The outcome of a step of which this instance is an arbiter. `words`: of all arbiters before it. `shown`, for a commit: every party's account, confirmed.
    Decide { agreed: Box<Agreed>, outcome: Outcome, shown: Vec<Shown>, words: Vec<Word> },
}

/// A leg of an instance's book: one entry, where there was none. Nobody signs it, and it moves nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BookLeg {
    pub path: Path,
    pub action: BookMove,
}

impl BookLeg {
    /// The entry it writes, in the ledger `inst` at its slot `slot`. `tables`: those of L1 that this receiver knows of its own instance.
    pub fn entry(&self, inst: &Root, slot: u64, tables: &BTreeMap<u64, Weights>) -> Result<(Root, Vec<u8>), String> {
        match &self.action {
            BookMove::Table { epoch, table } => {
                if tables.get(epoch) != Some(table) {
                    return Err("not a table of stakes that this receiver has from L1".into());
                }
                Ok((table_key(*epoch), table_value(table).to_vec()))
            }
            BookMove::Decide { agreed, outcome, shown, words } => {
                let (id, t) = (agreed.check()?, &agreed.terms);
                let me = t.arbiters.iter().position(|a| t.instance(a).is_some_and(|i| i.ledger == *inst)).ok_or("a step of which this instance is no arbiter")?;
                let record = Record { outcome: *outcome, slot };
                if me == 0 && !in_time(&record, t.deadline) {
                    return Err("a commit after the deadline, or a fail before it".into());
                }
                if words.len() != me {
                    return Err("not the word of every arbiter before this one".into());
                }
                agreed.say(&id, *outcome, words)?;
                if *outcome == Outcome::Commit {
                    agreed.all_hold(&id, shown, &[LaneState::Confirmed])?;
                }
                Ok((outcome_key(&id), record.to_bytes().to_vec()))
            }
        }
    }

    pub fn check(&self, inst: &Root, st: &LegStatement, tables: &BTreeMap<u64, Weights>) -> Result<(), String> {
        if st.key != wide(&book::address()) || st.deltas.iter().any(|d| d.delta != 0) {
            return Err("not the instance's book, or one that pays".into());
        }
        let (key, value) = self.entry(inst, st.slot, tables)?;
        let before = narrow(&st.before).ok_or("not a book's commitment")?;
        let after = self.path.write(&before, &key, &value).ok_or("the book has an entry there already, or this is not its path")?;
        if wide(&after) == st.after { Ok(()) } else { Err("the book after the entry".into()) }
    }
}

#[cfg(test)]
mod tests;
