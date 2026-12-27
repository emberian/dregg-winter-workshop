// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an instance can say to somebody who was not there: its certified statements, one after another from one that he knows, and accounts of the states they are of.
//!
//! **Whose word.** A statement names its whole history and is measured by the table of stakes that the statement before it leaves
//! ([`certified_with`]). When that table changes on the way, the new one is shown in the instance's book, in the state of the statement that ended the old one's term
//! ([`Turn`]): that state and no other, so two lines that are one up to there go on by one table. So
//! from [`Instance`], which has a statement and the table that certifies the next, everything else is checked and nobody is asked. A table that is not the one of
//! its days certifies nothing here, whoever signs with it later.
//!
//! **Each number.** A line has the certificate of every statement and not only the last. So of two lines that part, both have the certificates of the first number
//! at which they differ, measured by one table, and more than a third of its stake signed two statements of one number: what takes a bond on L1.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::finality::{Final, certified_with};
use dsig_solana_wire::keccak::HostKeccak256;

use super::super::Account;
use super::super::certified::{Certified, Named, Weights};
use super::super::evidence::Address;
use super::super::step::settle::Opening;
use super::super::step::{Root, short, wide};
use super::book::{self, Path, Place, Record, place_key, table_key, table_value};
use super::wire::Wire as _;
use crate::bushel_host::digest50;

/// Statements of a line, at most. Who has to show more of them does it in parts ([`Instance::after`]).
pub const MOST_STEPS: usize = 1 << 12;

/// More than `num / den` of the stake.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rule {
    pub num: u32,
    pub den: u32,
}

impl Rule {
    pub const TWO_THIRDS: Rule = Rule { num: 2, den: 3 };

    /// Two such quorums share more than a third, and all of the stake is one.
    pub fn sound(&self) -> bool {
        self.num < self.den && 3 * u64::from(self.num) >= 2 * u64::from(self.den)
    }

    pub fn met(&self, signed: u64, total: u64) -> bool {
        u128::from(signed) * u128::from(self.den) > u128::from(total) * u128::from(self.num)
    }
}

/// An instance as a step's parties agreed to take its word: from which statement on, by whose stake, and how much of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    /// Its vault, which its statements and headers name.
    pub vault: Address,
    /// Its ledger's name in what its accounts' owners sign ([`super::super::evidence::StepChain::instance`]).
    pub ledger: Root,
    /// The last statement that everybody takes.
    pub last: Final,
    /// The stakes that certify the next one.
    pub table: Weights,
    pub rule: Rule,
}

impl Instance {
    pub fn sound(&self) -> bool {
        self.last.instance == self.vault && self.table.sound() && self.rule.sound()
    }

    /// The same instance from the end of `line` on: its last statement there, and the stakes that certify the next. Whoever took its word from `self` takes it from there
    /// (Lean `CrossInstanceAtomicCommit.word_goes_on`).
    pub fn after(&self, line: &Line) -> Result<Instance, String> {
        if line.steps.is_empty() {
            return Err("a line without a statement".into());
        }
        let w = Walk::follow(self, line)?;
        Ok(Instance { last: w.last(), table: w.next()?.1.clone(), ..self.clone() })
    }

    pub fn digest(&self) -> [u8; 32] {
        book::bytes(&short(&digest50(b"solana-squared.instance/v1", &[&self.to_bytes()])))
    }
}

/// An account in the state after a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sight {
    pub header: Header,
    pub opening: Opening,
    pub key: Root,
    pub account: Account,
}

impl Sight {
    /// Whether the statement `n` of the instance with `vault` is of a state with this account.
    fn of(&self, vault: &Address, n: &Named) -> Result<(), String> {
        let h = &self.header;
        if h.digest(&HostKeccak256) != n.header || h.instance != *vault || h.seq.checked_add(1) != Some(n.statement.number) {
            return Err("a header that the statement is not of".into());
        }
        if self.opening.root(&self.key, &self.account).is_none_or(|r| wide(&r) != h.post_state) {
            return Err("an account that the state does not have".into());
        }
        Ok(())
    }

    /// The root of the instance's book; an error where this is another account, and `None` where the one at the book's address is no book.
    pub(super) fn book(&self) -> Result<Option<Root>, String> {
        if self.key == book::address() { Ok(book::root_of(&self.account)) } else { Err("not the book's address".into()) }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub certified: Certified,
    /// The instance's book after it, where that is asked for.
    pub book: Option<Sight>,
}

/// The table of `epoch`, as the book has it after the first statement that leaves the next one to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Turn {
    pub epoch: u64,
    pub path: Path,
    pub table: Weights,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Line {
    pub steps: Vec<Step>,
    pub turns: Vec<Turn>,
}

/// A line that was followed.
pub(super) struct Walk<'a> {
    of: &'a Instance,
    line: &'a Line,
    turns: BTreeMap<u64, &'a Turn>,
    /// The epochs whose tables certified the steps, and the tables.
    pub by: Vec<(u64, &'a Weights)>,
    /// By an epoch, the first step that leaves the next one to its table.
    ended: BTreeMap<u64, usize>,
}

impl<'a> Walk<'a> {
    /// Check every step of `line` from what `of` knows.
    pub fn follow(of: &'a Instance, line: &'a Line) -> Result<Self, String> {
        if !of.sound() || line.steps.len() > MOST_STEPS {
            return Err("no such instance, or too long a line".into());
        }
        let mut w = Walk { of, line, turns: line.turns.iter().map(|t| (t.epoch, t)).collect(), by: vec![], ended: BTreeMap::new() };
        for (i, s) in line.steps.iter().enumerate() {
            let (n, before) = (&s.certified.named, w.last());
            if !n.holds() || !before.followed_by(&HostKeccak256, &n.statement) {
                return Err(format!("step {i} does not go on from the one before"));
            }
            let by = w.next()?;
            w.signed(&s.certified, by.1).map_err(|e| format!("step {i}: {e}"))?;
            if let Some(b) = &s.book {
                b.of(&of.vault, n).map_err(|e| format!("step {i}: {e}"))?;
            }
            w.by.push(by);
            w.ended.entry(certified_with(&n.statement)).or_insert(i);
        }
        Ok(w)
    }

    /// Whether enough of `table` signed `c`.
    pub fn signed(&self, c: &Certified, table: &Weights) -> Result<(), String> {
        let signed = c.signed(table)?;
        if self.of.rule.met(signed, table.total) { Ok(()) } else { Err(format!("{signed} of {} is not enough of the stake", table.total)) }
    }

    /// The last statement followed so far.
    pub fn last(&self) -> Final {
        self.by.len().checked_sub(1).map_or(self.of.last, |i| self.line.steps[i].certified.named.statement)
    }

    /// The table that certifies the next statement, and its epoch.
    pub fn next(&self) -> Result<(u64, &'a Weights), String> {
        let epoch = certified_with(&self.last());
        if epoch == certified_with(&self.of.last) {
            return Ok((epoch, &self.of.table));
        }
        let t = *self.turns.get(&epoch).ok_or("a table of stakes that is not shown")?;
        let root = self.line.steps[self.ended[&epoch]].book.as_ref().ok_or("a table without the book")?.book()?;
        if !t.table.sound() || root.is_none() || t.path.root(&table_key(epoch), Some(&table_value(&t.table))) != root {
            return Err("a table of stakes that the book does not have".into());
        }
        Ok((epoch, &t.table))
    }

    pub fn book(&self, i: usize) -> Result<&'a Sight, String> {
        self.line.steps.get(i).and_then(|s| s.book.as_ref()).ok_or_else(|| format!("step {i} without the book"))
    }
}

/// An account of an instance after the last statement of a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub line: Line,
    pub sight: Sight,
}

impl Shown {
    pub fn check(&self, of: &Instance) -> Result<&Account, String> {
        Walk::follow(of, &self.line)?;
        self.sight.of(&of.vault, &self.line.steps.last().ok_or("a line without a statement")?.certified.named)?;
        Ok(&self.sight.account)
    }
}

/// What an arbiter has at one place of a step: a line whose books have nothing there up to step `since`, and from there on this.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Said {
    pub line: Line,
    pub since: u32,
    pub record: Record,
    /// The record's path in the book after each step.
    pub paths: Vec<Path>,
}

impl Said {
    /// What an arbiter with these `books` after each step of `line` has at `place` of `step`, if it has anything.
    pub fn of<'b>(line: Line, books: impl Iterator<Item = &'b book::Book>, step: &Root, place: Place) -> Option<Self> {
        let key = place_key(step, place);
        let (has, paths): (Vec<_>, Vec<_>) = books.map(|b| (b.get(&key).and_then(Record::from_bytes), b.path(&key))).unzip();
        let since = has.iter().position(Option::is_some)?;
        Some(Said { line, since: since as u32, record: has[since]?, paths })
    }

    /// The record at `place` of `step` that the instance `of` has. A line on which it was once another, or gone, says nothing: it convicts
    /// ([`super::audit::Fault::Altered`]).
    pub fn check(&self, of: &Instance, step: &Root, place: Place) -> Result<Record, String> {
        let (w, key, since) = (Walk::follow(of, &self.line)?, place_key(step, place), self.since as usize);
        if since >= self.line.steps.len() || self.paths.len() != self.line.steps.len() {
            return Err("a line without the record".into());
        }
        for (i, p) in self.paths.iter().enumerate() {
            let is = self.record.to_bytes();
            let root = w.book(i)?.book()?;
            if root.is_none() || p.root(&key, (i >= since).then_some(&is[..])) != root {
                return Err(format!("the record after step {i} is another"));
            }
        }
        if !in_batch(&w, since, self.record.slot)? {
            return Err("a record with a slot that its batch had not".into());
        }
        Ok(self.record)
    }
}

/// Whether the batch of step `i` had the ledger's slot `slot`, as far as the line shows it.
pub(super) fn in_batch(w: &Walk<'_>, i: usize, slot: u64) -> Result<bool, String> {
    let from = i.checked_sub(1).map(|b| w.book(b)).transpose()?.map_or(0, |s| s.opening.slot());
    Ok((from..=w.book(i)?.opening.slot()).contains(&slot))
}
