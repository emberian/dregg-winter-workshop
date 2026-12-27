// SPDX-License-Identifier: AGPL-3.0-or-later
//! One step of several people in instances that know nothing of each other: all of it is done or none (Lean `PanZk.Zkvm.CrossInstanceAtomicCommit`, `ArbiterPanel`).
//!
//! Alice's deed is in one instance and Bo's money in another. Each is moved under a key of the step ([`LaneKey`]) by its owner, and leaves it for the
//! other or goes back, as a panel of arbiters says. An arbiter is any instance that keeps a book ([`book`]). None of these instances reads another's
//! state, none has to be trusted by all, and there is no bridge, no wrapped token and no committee between them.
//!
//! **The agreement** ([`Terms`]) names the parties, the arbiters with their deadlines and how many of them have to answer ([`Panel`]), and for each instance the statement and the stakes from which its word is
//! taken, and how much of the stake it takes ([`Instance`]). Each payer signs all of it. The step's name is its digest, so none of that can be changed afterwards.
//!
//! 1. *Lock.* A payer moves what it gives into an account under the step's key. [`Move::Fund`]
//! 2. *Confirm.* Shown that every party's is there, the account is confirmed. [`Move::Confirm`]
//! 3. *Prepare.* Shown that all are confirmed, each arbiter writes before its deadline that it is for a commit. [`Act::Commit`]
//! 4. *Accept.* Shown that `l` arbiters are for one outcome, each writes that it accepts it. [`Act::Accept`]
//! 5. *Take.* Shown `l` that accepted one outcome in one view, the account pays: the payee on a commit, and the payer on a fail. [`Move::Take`]
//!
//! When that has not happened by the deadline, the arbiters leave the first view for the next ([`Act::Enter`]), each with what it accepted last. There one of them, another in each view, says first what
//! it is to be: the outcome that was accepted last by any of `l`, or a fail if by none ([`Act::Prepare`]). They prepare and accept that as before, or go on to a view that lasts longer.
//!
//! **What it takes to be safe.** Of `m` arbiters, `l` of whom decide, `2 (m - l) + 1` ([`Panel::safe`]): then two accounts that paid did so by one outcome, whatever all the
//! other instances did (Lean `one_safe_panel_agrees`), and no count that asks for fewer does (Lean `price`). Where all have to answer, `l = m`, one is enough. An account that is not confirmed pays nobody on a commit. No account has a time of its own
//! at which it gives up: that is how one side pays and the other does not.
//!
//! **What stops nobody.** Up to `m - l` arbiters that are frozen, abandoned, without a quorum for good, or slow: the others always can decide (Lean `panel_never_deadlocks`). An arbiter that answers with two outcomes is
//! convicted ([`audit`]), and where the parties agreed so ([`Terms::passes_convicted`]) the conviction stands in the place of its word, also with `l = m`. That gives up nothing: an arbiter on the rules is never convicted.
//! A party that never locks: the deadlines pass, and anybody has the arbiters end the step with a fail.
//!
//! **What locks everybody's money.** More arbiters that stop than `m - l`, with none convicted. With `l = m` that is one. The stake in a step's account leaves by [`Move::Take`] alone, and a frozen vault does not let such an account out
//! either. So two strangers who each bring an arbiter of their own choose between a word that either can withhold and a third instance; three with `l = 2` need all three on the rules, and four with `l = 3` bear one that is gone or lies.
//!
//! **However late.** What an arbiter wrote is shown by its certificates one after another, and nobody takes more than [`line::MOST_STEPS`] of them at once: 4,096 batches, some 45 hours where one comes every 40 seconds.
//! Who has to show more does it in parts: an arbiter's book has how far another was followed ([`BookMove::Follow`]), and so has an account ([`Move::Follow`]), from the slot on that its party's terms have for that ([`Party::follows`]). Before
//! it an account is what the others were shown.
//!
//! **When stakes change on the way.** An instance's book has the table of stakes of each epoch ([`BookMove::Table`]), so whoever follows it from the agreement on goes from table to
//! table by certified states alone ([`line`]). A table that signs after its days is not listened to. What is not followed: a table that L1 took up anew because an instance had
//! no quorum for days (`dsig_solana_wire::finality::anew`). Such an arbiter is one that does not answer.
//!
//! These legs are claims that the stakers of an instance check before they sign its batch. L1 does not check them, so a batch with one settles only in a vault that takes its stakers' certificate for that: a vault
//! that names a step ledger does not settle it (`step::l1_claims`). A party may instead have what it gives in an account of [`panel`], under a key that is a program: there the arbiters seal what they accepted, and the proof of the
//! closed step book reads their seals, so nobody is left a claim to check. Two accounts of one ledger, a private child's and a venue's, need none of this: one transaction has a leg of each, and the ledger's proof has both or neither.

pub mod audit;
pub mod book;
pub mod line;
pub mod panel;
pub mod wire;

use std::collections::{BTreeMap, BTreeSet};

use audit::{Conviction, in_time, judge};
use book::{Entry, Lock, Outcome, Path, Place, Record, place_key, reached_key, table_key, table_value};
use line::{Instance, Line, Said, Shown};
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
    /// The slot of its ledger from which anybody moves on, for its account, the statements that the instances' words are taken from ([`Move::Follow`]). Well after the arbiters'
    /// deadlines: from then on the account is not shown to be confirmed any more.
    pub follows: u64,
    /// The trees of one-time keys of the payee and the payer, when what this party gives is in an account that the proof of a batch lets go ([`panel`]). Without them it is in one under [`LaneKey`].
    pub trees: Option<[Root; 2]>,
}

/// One of the panel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arbiter {
    pub vault: Address,
    /// The slot of its ledger from which it is for no commit that is not locked, and may leave the first view.
    pub deadline: u64,
    /// The root of the tree of one-time keys by which it seals, for this step alone, what it accepted ([`panel::seal`]). Zero for one that seals nothing.
    pub seals: Root,
}

/// The arbiters, and how many of them end a step (Lean `ArbiterPanel.Panel`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Panel {
    /// In the order in which they speak first in a view. A party's instance may be one.
    pub arbiters: Vec<Arbiter>,
    /// `l`: more than half of them, up to all.
    pub answers: u32,
    /// View `v` lasts `v` times as many slots of an arbiter's ledger.
    pub patience: u64,
}

impl Panel {
    /// How many have to be on the rules (Lean `Panel.s`).
    pub fn safe(&self) -> usize {
        2 * (self.arbiters.len() - self.answers as usize) + 1
    }

    /// Who speaks first in `view`, from 1 on (Lean `Panel.coord`).
    pub fn first(&self, view: u32) -> u32 {
        (view - 1) % self.arbiters.len() as u32
    }

    pub fn sound(&self) -> bool {
        let (m, l) = (self.arbiters.len(), self.answers as usize);
        let vaults: BTreeSet<_> = self.arbiters.iter().map(|a| a.vault).collect();
        (1..=MOST).contains(&m) && vaults.len() == m && l <= m && m < 2 * l
    }

    /// Of enough of them that one is not among those who may be gone.
    fn some(&self) -> u32 {
        self.arbiters.len() as u32 - self.answers + 1
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    /// One an instance.
    pub parties: Vec<Party>,
    pub panel: Panel,
    /// Whether a conviction of an arbiter does for its word.
    pub passes_convicted: bool,
    /// Every instance named above, once.
    pub instances: Vec<Instance>,
}

impl Terms {
    /// The step's name: of all of it, the shares of stake that count for an instance's word included.
    pub fn id(&self) -> Root {
        short(&digest50(b"solana-squared.atomic-step/v2", &[&self.to_bytes()]))
    }

    pub fn instance(&self, vault: &Address) -> Option<&Instance> {
        self.instances.iter().find(|i| i.vault == *vault)
    }

    /// Whether these are terms at all: parties of different instances, a panel, and of each instance one sound account.
    pub fn sound(&self) -> bool {
        let parties: BTreeSet<_> = self.parties.iter().map(|p| p.vault).collect();
        let arbiters: BTreeSet<_> = self.panel.arbiters.iter().map(|a| a.vault).collect();
        let named: BTreeSet<_> = self.instances.iter().map(|i| i.vault).collect();
        let ledgers: BTreeSet<_> = self.instances.iter().map(|i| i.ledger).collect();
        (1..=MOST).contains(&parties.len())
            && parties.len() == self.parties.len()
            && self.panel.sound()
            && [named.len(), ledgers.len()] == [self.instances.len(); 2]
            && named == parties.union(&arbiters).copied().collect()
            && self.instances.iter().all(Instance::sound)
            && self.parties.iter().all(|p| p.amount > 0 && i64::try_from(p.amount).is_ok())
            && (self.parties.iter().all(|p| p.trees.is_none()) || self.sealers().is_some_and(|s| !s.trees.contains(&super::step::ZERO)))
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

    /// What is known of the instances of the step `id`, when some were followed so far already.
    fn known<'a>(&'a self, id: Root, reached: impl Iterator<Item = &'a Instance>) -> Known<'a> {
        Known { terms: &self.terms, id, reached: reached.map(|i| (i.vault, i)).collect() }
    }
}

/// A step, and from where on its instances' words are taken.
struct Known<'a> {
    terms: &'a Terms,
    id: Root,
    reached: BTreeMap<Address, &'a Instance>,
}

impl Known<'_> {
    /// What `f` makes of the instance with `vault` from where it was followed to, or else from the terms on. Anybody follows, along any line that the instance's stakers certified: one that has two may be
    /// followed on the other, and what it said on the first counts as before.
    fn of<T>(&self, vault: &Address, f: impl Fn(&Instance) -> Result<T, String>) -> Result<T, String> {
        let there = self.reached.get(vault).ok_or_else(String::new).and_then(|i| f(i));
        there.or_else(|_| f(self.terms.instance(vault).ok_or("no such instance")?))
    }

    /// That what party `i` gives is under the step's key, and in one of `states`. One that was followed further is not shown so ([`Party::follows`]).
    fn holds(&self, i: usize, shown: &Shown, states: &[LaneState]) -> Result<(), String> {
        let p = &self.terms.parties[i];
        let v = self.of(&p.vault, |of| shown.check(of).cloned()).map_err(|e| format!("party {i}: {e}"))?;
        let proven = self.terms.proven(i);
        let vk = proven.map_or_else(|| short(&LaneKey { step: self.id, party: i as u32 }.digest()), |t| t.vk());
        let v = v.as_vk().filter(|v| v.vk == wide(&vk)).ok_or_else(|| format!("party {i}: an account under another key"))?;
        // One that the proof lets go pays nobody before the panel has decided, so it is there as one that is confirmed is.
        let there = if proven.is_some() { v.commitment == wide(&panel::OPEN) } else { states.iter().any(|s| v.commitment == wide(&s.commitment(&[]))) };
        if !there || net(&v.port, p.asset) < i128::from(p.amount) {
            return Err(format!("party {i}: what it gives is not there"));
        }
        Ok(())
    }

    fn all_hold(&self, shown: &[Shown], states: &[LaneState]) -> Result<(), String> {
        if shown.len() != self.terms.parties.len() {
            return Err("not every party's account".into());
        }
        shown.iter().enumerate().try_for_each(|(i, s)| self.holds(i, s, states))
    }

    /// That arbiter `i` has at `place` what `want` takes, or is convicted (Lean `Arbiter.Answers`).
    fn says(&self, i: u32, place: Place, word: &Word, want: impl Fn(Entry) -> bool) -> Result<(), String> {
        let a = self.terms.panel.arbiters.get(i as usize).ok_or("no such arbiter")?;
        let said = match word {
            Word::Said(s) => self.of(&a.vault, |of| s.check(of, &self.id, place)).and_then(|r| {
                if want(r.entry) && in_time(place, &r, a.deadline) { Ok(()) } else { Err("another entry, or one that is not in its time".into()) }
            }),
            Word::Convicted(_) if !self.terms.passes_convicted => Err("the parties did not agree to pass over a convicted arbiter".into()),
            Word::Convicted(c) => self.of(&a.vault, |of| judge(of, Some((&self.id, a.deadline)), c)).map(drop),
        };
        said.map_err(|e| format!("arbiter {i}: {e}"))
    }

    /// That `need` arbiters say so, each once (Lean `Enough`). `me`: the one whose book is written, where its own entry is one of them.
    fn enough(&self, need: u32, place: Place, words: &[Voice], me: Option<u32>, want: impl Fn(Entry) -> bool) -> Result<(), String> {
        if words.windows(2).any(|w| w[0].arbiter >= w[1].arbiter) || words.iter().any(|w| Some(w.arbiter) == me) {
            return Err("an arbiter twice, or out of its order".into());
        }
        words.iter().try_for_each(|w| self.says(w.arbiter, place, &w.word, &want))?;
        let n = words.len() + usize::from(me.is_some());
        if n >= need as usize { Ok(()) } else { Err(format!("{n} arbiters of the {need} that it takes")) }
    }
}

/// What stands for an arbiter's entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Word {
    Said(Box<Said>),
    /// Nothing that it says counts, so it counts for any.
    Convicted(Box<Conviction>),
}

/// The word of the arbiter with this number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Voice {
    pub arbiter: u32,
    pub word: Word,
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
    /// The account's commitment, when the instances were followed as far as `reached` says ([`Move::Follow`]).
    pub fn commitment(&self, reached: &[Instance]) -> Root {
        let to: Vec<u8> = reached.iter().flat_map(Instance::digest).collect();
        short(&digest50(b"solana-squared.lane-state/v2", &[&[*self as u8], &to]))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    /// Anybody adds to it.
    Fund,
    /// Anybody confirms it, shown that each party's account is there.
    Confirm { shown: Vec<Shown> },
    /// The payee takes it on a commit, and the payer on a fail, shown enough arbiters that accepted that in `view`.
    Take { outcome: Outcome, view: u32, words: Vec<Voice>, signature: [u8; 64] },
    /// The payer takes what was there beyond that.
    Rest { signature: [u8; 64] },
    /// Anybody has it take the word of the instance with `vault` from the end of `line` on.
    Follow { vault: Address, line: Line },
}

/// A leg of such an account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaneLeg {
    pub key: LaneKey,
    pub before: LaneState,
    /// The instances that it follows from later than the terms say, in the order of their vaults.
    pub reached: Vec<Instance>,
    /// The step's terms. Funding needs none.
    pub agreed: Option<Agreed>,
    pub action: Move,
}

impl LaneLeg {
    /// Of a leg in the ledger `inst` whose account has this key: `signed` is what its signer signs of `st`.
    pub fn check(&self, inst: &Root, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        let moves = |to: LaneState, reached: &[Instance]| {
            let states = [self.before.commitment(&self.reached), to.commitment(reached)];
            if [st.before, st.after] == states.map(|s| wide(&s)) { Ok(()) } else { Err("not the account's states".to_string()) }
        };
        let goes = |to| moves(to, &self.reached);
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
        let known = agreed.known(id, self.reached.iter());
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
                known.all_hold(shown, &[LaneState::Locked, LaneState::Confirmed])
            }
            Move::Take { outcome, view, words, signature } => {
                match (outcome, self.before) {
                    (_, LaneState::Done) => return Err("it has paid".into()),
                    (Outcome::Commit, LaneState::Locked) => return Err("a commit of an account that is not confirmed".into()),
                    (Outcome::Commit, _) => (takes(Some(p.amount))?, by(&p.payee, signature)?),
                    // Whatever is there, also where it is too little for the step.
                    (Outcome::Fail, _) => (takes(None)?, by(&p.payer, signature)?),
                };
                goes(LaneState::Done)?;
                known.enough(agreed.terms.panel.answers, Place::Accept(*view), words, None, |e| e == Entry::Vote(*outcome))
            }
            Move::Rest { signature } => {
                if self.before != LaneState::Done {
                    return Err("it has not paid yet".into());
                }
                goes(LaneState::Done)?;
                takes_any(st)?;
                by(&p.payer, signature)
            }
            Move::Follow { vault, line } => {
                if st.slot < p.follows || st.deltas.iter().any(|d| d.delta != 0) {
                    return Err("before its time, or a following that pays".into());
                }
                let next = known.of(vault, |of| of.after(line))?;
                let mut reached = self.reached.clone();
                match reached.binary_search_by_key(vault, |i| i.vault) {
                    Ok(at) => reached[at] = next,
                    Err(at) => reached.insert(at, next),
                }
                moves(self.before, &reached)
            }
        }
    }
}

fn takes_any(st: &LegStatement) -> Result<(), String> {
    if st.deltas.iter().all(|d| d.delta <= 0) { Ok(()) } else { Err("a taking that gives".into()) }
}

// --- An instance's book ---

/// What the book has at a place of the step, before the leg.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Own {
    pub place: Place,
    pub record: Option<Record>,
    pub path: Path,
}

impl Own {
    pub fn of(book: &book::Book, step: &Root, place: Place) -> Self {
        let key = place_key(step, place);
        Own { place, record: book.get(&key).and_then(Record::from_bytes), path: book.path(&key) }
    }
}

/// That the book has that another instance was followed so far for the step, the `times`-th time after the first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reached {
    pub times: u32,
    pub instance: Instance,
    pub path: Path,
}

impl Reached {
    fn there(&self, id: &Root, root: &Root) -> Result<(), String> {
        let key = reached_key(id, &self.instance.vault, self.times);
        if self.path.root(&key, Some(&self.instance.digest())) == Some(*root) { Ok(()) } else { Err("the book does not have that an instance was followed so far".into()) }
    }
}

/// What an arbiter does in a step (Lean `ArbiterPanel.Law`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Act {
    /// In the first view, 0, it is for a commit. `shown`: every party's account, confirmed.
    Commit { shown: Vec<Shown> },
    /// It goes on to `view`. `words`: of those who are in the view before, whose time is over; or, if it is `behind`, of some who are in `view`.
    Enter { view: u32, words: Vec<Voice>, behind: bool },
    /// In a later view it is for `outcome`. `entered`: of those who came to `view`; `lock`: the highest view in which one of them accepted anything, and those who prepared that
    /// there; `first`: the word of whoever speaks first in `view`, if that is another.
    Prepare { view: u32, outcome: Outcome, entered: Vec<Voice>, lock: Option<(u32, Vec<Voice>)>, first: Option<Word> },
    /// It accepts what those of `prepared` are for in `view`.
    Accept { view: u32, outcome: Outcome, prepared: Vec<Voice> },
}

impl Act {
    pub fn place(&self) -> Place {
        match self {
            Act::Commit { .. } => Place::Prepare(0),
            Act::Enter { view, .. } => Place::Enter(*view),
            Act::Prepare { view, .. } => Place::Prepare(*view),
            Act::Accept { view, .. } => Place::Accept(*view),
        }
    }

    /// What of the arbiter's own book it is judged by.
    fn asks(&self) -> Vec<Place> {
        use Place::*;
        match self {
            Act::Commit { .. } => vec![Enter(1)],
            Act::Enter { view, .. } => vec![Accept(view.saturating_sub(1)), Enter(view.saturating_sub(1))],
            Act::Prepare { view, lock, .. } => [Enter(*view), Enter(view.saturating_add(1))].into_iter().chain(lock.as_ref().map(|l| Prepare(l.0))).collect(),
            Act::Accept { view, .. } => vec![Enter(*view), Enter(view.saturating_add(1)), Prepare(*view)],
        }
    }

    /// The leg by which the arbiter that has `book` does it.
    pub fn leg(self, agreed: &Agreed, book: &book::Book, reached: Vec<Reached>) -> BookLeg {
        let id = agreed.terms.id();
        let own = self.asks().into_iter().map(|p| Own::of(book, &id, p)).collect();
        BookLeg { path: book.path(&place_key(&id, self.place())), action: BookMove::Arbitrate { agreed: Box::new(agreed.clone()), own, reached, act: self } }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BookMove {
    /// The table of stakes of `epoch`, as this instance's stakers know it from L1.
    Table { epoch: u64, table: Weights },
    /// What this instance writes of a step of which it is an arbiter. `own`: what the act asks of this book; `reached`: instances followed so far.
    Arbitrate { agreed: Box<Agreed>, own: Vec<Own>, reached: Vec<Reached>, act: Act },
    /// The instance with `vault` is followed along `line`, from `before` on, or from the terms.
    Follow { agreed: Box<Agreed>, vault: Address, before: Option<Reached>, line: Line },
}

/// The arbiter that writes, and its book before.
struct Writer<'a> {
    me: u32,
    id: &'a Root,
    root: &'a Root,
    own: &'a [Own],
    slot: u64,
}

impl Writer<'_> {
    /// What its book has at `place`.
    fn at(&self, place: Place) -> Result<Option<Record>, String> {
        let o = self.own.iter().find(|o| o.place == place).ok_or_else(|| format!("the book's {place:?} is not shown"))?;
        let is = o.record.map(|r| r.to_bytes());
        if o.path.root(&place_key(self.id, place), is.as_ref().map(|b| &b[..])) == Some(*self.root) { Ok(o.record) } else { Err(format!("the book has something else at {place:?}")) }
    }

    /// Itself, if its book has at `place` what `want` takes. It need not show it.
    fn counts(&self, place: Place, want: impl Fn(Entry) -> bool) -> Option<u32> {
        self.at(place).ok().flatten().is_some_and(|r| want(r.entry)).then_some(self.me)
    }

    /// That it is in `view` and has not gone on.
    fn is_in(&self, view: u32) -> Result<(), String> {
        if view > 0 && self.at(Place::Enter(view))?.is_none() {
            return Err("a view that it has not come to".into());
        }
        if self.at(Place::Enter(view.checked_add(1).ok_or("a view")?))?.is_some() { Err("a view that it has left".into()) } else { Ok(()) }
    }

    /// What it accepted last, up to `view` (Lean `lockOf`).
    fn lock(&self, view: u32) -> Result<Lock, String> {
        Ok(match (self.at(Place::Accept(view))?, view) {
            (Some(Record { entry: Entry::Vote(o), .. }), _) => Some((view, o)),
            (_, 0) => None,
            _ => match self.at(Place::Enter(view))? {
                Some(Record { entry: Entry::Lock(k), .. }) => k,
                _ => None,
            },
        })
    }

    /// What it writes by `act`, if the law has it (Lean `Law`).
    fn writes(&self, k: &Known<'_>, act: &Act) -> Result<Entry, String> {
        let panel = &k.terms.panel;
        match act {
            Act::Commit { shown } => {
                if self.slot >= panel.arbiters[self.me as usize].deadline {
                    return Err("a commit after the deadline".into());
                }
                self.is_in(0)?;
                k.all_hold(shown, &[LaneState::Confirmed])?;
                Ok(Entry::Vote(Outcome::Commit))
            }
            Act::Enter { view, words, behind } => {
                let from = view.checked_sub(1).ok_or("the first view is not entered")?;
                if from == 0 {
                    if self.slot < panel.arbiters[self.me as usize].deadline {
                        return Err("before the deadline".into());
                    }
                } else {
                    let since = self.at(Place::Enter(from))?.ok_or("a view that it has not come to")?;
                    if *behind {
                        k.enough(panel.some(), Place::Enter(*view), words, None, |_| true)?;
                    } else {
                        if self.slot < since.slot.saturating_add(panel.patience.saturating_mul(u64::from(from))) {
                            return Err("before the view is over".into());
                        }
                        k.enough(panel.answers, Place::Enter(from), words, Some(self.me), |_| true)?;
                    }
                }
                Ok(Entry::Lock(self.lock(from)?))
            }
            Act::Prepare { view, outcome, entered, lock, first } => {
                if *view == 0 {
                    return Err("the first view is for a commit".into());
                }
                self.is_in(*view)?;
                let vote = |e| e == Entry::Vote(*outcome);
                match lock {
                    None if *outcome == Outcome::Commit => return Err("a commit that nobody accepted".into()),
                    None => {}
                    Some((v, _)) if v >= view => return Err("a lock of a later view".into()),
                    Some((v, words)) => k.enough(panel.answers, Place::Prepare(*v), words, self.counts(Place::Prepare(*v), vote), vote)?,
                }
                let highest = lock.as_ref().map(|l| l.0);
                let below = |e| matches!(e, Entry::Lock(l) if l.map(|l| l.0) <= highest);
                k.enough(panel.answers, Place::Enter(*view), entered, self.counts(Place::Enter(*view), below), below)?;
                let speaks = panel.first(*view);
                if speaks != self.me {
                    k.says(speaks, Place::Prepare(*view), first.as_ref().ok_or("without the word of who speaks first")?, vote)?;
                }
                Ok(Entry::Vote(*outcome))
            }
            Act::Accept { view, outcome, prepared } => {
                self.is_in(*view)?;
                let vote = |e| e == Entry::Vote(*outcome);
                k.enough(panel.answers, Place::Prepare(*view), prepared, self.counts(Place::Prepare(*view), vote), vote)?;
                Ok(Entry::Vote(*outcome))
            }
        }
    }
}

/// A leg of an instance's book: one entry, where there was none. Nobody signs it, and it moves nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BookLeg {
    pub path: Path,
    pub action: BookMove,
}

impl BookLeg {
    /// The entry it writes, in the ledger `inst` at its slot `slot`, whose book has the root `root`. `tables`: those of L1 that this receiver knows of its own instance.
    pub fn entry(&self, inst: &Root, root: &Root, slot: u64, tables: &BTreeMap<u64, Weights>) -> Result<(Root, Vec<u8>), String> {
        match &self.action {
            BookMove::Table { epoch, table } => {
                if tables.get(epoch) != Some(table) {
                    return Err("not a table of stakes that this receiver has from L1".into());
                }
                Ok((table_key(*epoch), table_value(table).to_vec()))
            }
            BookMove::Arbitrate { agreed, own, reached, act } => {
                let (id, t) = (agreed.check()?, &agreed.terms);
                let mine = |a: &Arbiter| t.instance(&a.vault).is_some_and(|i| i.ledger == *inst);
                let me = t.panel.arbiters.iter().position(mine).ok_or("a step of which this instance is no arbiter")? as u32;
                reached.iter().try_for_each(|r| r.there(&id, root))?;
                let known = agreed.known(id, reached.iter().map(|r| &r.instance));
                let entry = Writer { me, id: &id, root, own, slot }.writes(&known, act)?;
                Ok((place_key(&id, act.place()), Record { entry, slot }.to_bytes().to_vec()))
            }
            BookMove::Follow { agreed, vault, before, line } => {
                let id = agreed.check()?;
                before.iter().try_for_each(|r| r.there(&id, root))?;
                if before.as_ref().is_some_and(|r| r.instance.vault != *vault) {
                    return Err("another instance".into());
                }
                let next = agreed.known(id, before.iter().map(|r| &r.instance)).of(vault, |of| of.after(line))?;
                let times = before.as_ref().map_or(Some(0), |r| r.times.checked_add(1)).ok_or("followed too often")?;
                Ok((reached_key(&id, vault, times), next.digest().to_vec()))
            }
        }
    }

    pub fn check(&self, inst: &Root, st: &LegStatement, tables: &BTreeMap<u64, Weights>) -> Result<(), String> {
        if st.key != wide(&book::address()) || st.deltas.iter().any(|d| d.delta != 0) {
            return Err("not the instance's book, or one that pays".into());
        }
        let before = narrow(&st.before).ok_or("not a book's commitment")?;
        let (key, value) = self.entry(inst, &before, st.slot, tables)?;
        let after = self.path.write(&before, &key, &value).ok_or("the book has an entry there already, or this is not its path")?;
        if wide(&after) == st.after { Ok(()) } else { Err("the book after the entry".into()) }
    }
}

#[cfg(test)]
mod tests;
