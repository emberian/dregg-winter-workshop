// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whose word was broken, and by whom.
//!
//! **A disagreement** ([`disagreement`]). Two lines of one arbiter that both pass [`Said::check`], one with a commit and one with a fail, part at some number: along one line
//! a record never changes. At the first number at which they differ both statements follow the same one, one table certified both, and who
//! signed both is convicted by its own two signatures ([`Verdict::pairs`]), which is all that L1 needs to take its bond
//! (`Final::conflicts`). Nothing is run again and nobody has to give anything out: the two lines have it all (Lean `CrossInstanceAtomicCommit.disagreement_convicts`).
//!
//! **A step that no staker on the rules signs** ([`Fault::Altered`], [`Fault::Late`]). Whoever signs a statement has run its batch on the state before. A batch
//! that takes a record out of the book, writes another over it, or writes an outcome on the wrong side of the deadline does not run. So every signer of that one statement is
//! convicted. L1 has no such evidence today; an agreement may let the others go on without that arbiter ([`super::Terms::passes_convicted`]).
//!
//! **What does not convict.** Statements of two numbers, whatever they are of: a staker that was away may go on from another line than it once saw locked. A
//! table's stakers signing after their epoch: they sign what others certify. And a commit of one step is never judged by the deadline of another ([`judge`]).

use std::collections::BTreeSet;

use dsig_solana_wire::finality::{Final, certified_with};
use dsig_solana_wire::keccak::HostKeccak256;

use super::super::certified::{Certified, Signature, Weights};
use super::super::evidence::Address;
use super::super::step::Root;
use super::book::{Outcome, Path, Record, outcome_key};
use super::line::{Instance, Line, Said, Walk, in_batch};

/// How the word of an instance was broken. The first four are two statements of one number, and the others one statement of a state that does not follow.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AuditCase {
    /// The two go on from different statements.
    TwoHeads,
    /// The two are of one term, after one statement.
    NonCollinearChains,
    /// One ends the term of the table that certified it, and the other goes on in it.
    PastHandover,
    /// Both end the term, so the next table is another's to say on each.
    TwoSuccessors,
    /// The other outcome over the record, in the term that shows it.
    BothIncompatibleStatements,
    /// An outcome on the wrong side of the deadline, or with a slot that its batch had not.
    WrongHeightAgainstDeadline,
    /// The record gone in the term that shows it.
    MissingRecordAtStatementDigest,
    /// The record gone in a later term.
    RecordLostAcrossEpoch,
    /// The other outcome over the record, in a later term.
    StatementAgainstInheritedRecord,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Two statements of the number after the line, both certified by its next table. `head`: the statement that `b` goes on from, where that is not the line's last.
    Twice { a: Certified, b: Certified, head: Option<Final> },
    /// The book has `was` for `step` after step `since` of the line and after the last but one, and after the last it has `now`. The paths are in these three; none for the
    /// last where the book itself is gone.
    Altered { step: Root, since: u32, was: Record, now: Option<Record>, paths: [Path; 2], after: Option<Path> },
    /// The last step of the line writes `record` for `step`, on the wrong side of the deadline or with a slot that is not its batch's.
    Late { step: Root, record: Record, before: Option<Path>, after: Path },
}

/// That an instance's word cannot be taken: a line from what is agreed of the instance, and what is wrong after it or at its end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conviction {
    pub line: Line,
    pub fault: Fault,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub case: AuditCase,
    /// The epoch of the table that they certified by.
    pub epoch: u64,
    pub culprits: BTreeSet<Address>,
    /// Their stake in it, of `total`: always more than a third.
    pub stake: u64,
    pub total: u64,
    /// For each culprit its two signatures of two statements of one number: evidence for L1.
    pub pairs: Vec<(Address, [(Final, Signature); 2])>,
}

fn verdict(case: AuditCase, epoch: u64, table: &Weights, who: BTreeSet<Address>, pairs: Vec<(Address, [(Final, Signature); 2])>) -> Result<Verdict, String> {
    let culprits: BTreeSet<Address> = who.into_iter().filter(|k| table.stake(k) > 0).collect();
    let stake = u64::try_from(table.stake_of(&culprits)).map_err(|_| "a table of stakes")?;
    if 3 * u128::from(stake) <= u128::from(table.total) {
        return Err("no more than a third of the stake".into());
    }
    Ok(Verdict { case, epoch, pairs: pairs.into_iter().filter(|p| culprits.contains(&p.0)).collect(), culprits, stake, total: table.total })
}

/// Judge `c` by what is agreed of the instance `of`. `lane`: the step in which it decides first, and its deadline. What it did to any other record convicts it as well; the deadline is
/// of that step alone.
pub fn judge(of: &Instance, lane: Option<(&Root, u64)>, c: &Conviction) -> Result<Verdict, String> {
    let w = Walk::follow(of, &c.line)?;
    // The last step, the table that certified it, and who signed it.
    let last = || {
        let i = c.line.steps.len().checked_sub(1).ok_or("a line without a statement")?;
        Ok::<_, String>((i, w.by[i].0, w.by[i].1, c.line.steps[i].certified.signers()))
    };
    let has = |i: usize, step: &Root, r: Option<&Record>, p: &Path| {
        let root = w.book(i)?.book()?;
        let is = r.map(Record::to_bytes);
        if root.is_some() && p.root(&outcome_key(step), is.as_ref().map(|b| &b[..])) == root { Ok(()) } else { Err(format!("the book after step {i} does not have that")) }
    };
    match &c.fault {
        Fault::Twice { a, b, head } => {
            let ((epoch, table), before) = (w.next()?, w.last());
            let [x, y] = [a, b].map(|c| c.named.statement);
            if !a.named.holds() || !b.named.holds() || !before.followed_by(&HostKeccak256, &x) || !x.conflicts(&y) {
                return Err("not two statements of the next number".into());
            }
            let from = head.as_ref().unwrap_or(&before);
            if !from.followed_by(&HostKeccak256, &y) || certified_with(from) != epoch {
                return Err("a statement that this table does not certify".into());
            }
            w.signed(a, table)?;
            w.signed(b, table)?;
            let ends = |s: &Final| certified_with(s) != epoch;
            let case = match (y.before != x.before, ends(&x), ends(&y)) {
                (true, ..) => AuditCase::TwoHeads,
                (_, true, true) => AuditCase::TwoSuccessors,
                (_, false, false) => AuditCase::NonCollinearChains,
                _ => AuditCase::PastHandover,
            };
            let of_b = |k: &Address| b.signatures.iter().find(|s| s.0 == *k).map(|s| (y, s.1));
            let pairs: Vec<_> = a.signatures.iter().filter_map(|(k, s)| Some((*k, [(x, *s), of_b(k)?]))).collect();
            verdict(case, epoch, table, pairs.iter().map(|p| p.0).collect(), pairs)
        }
        Fault::Altered { step, since, was, now, paths, after } => {
            let (i, epoch, table, signers) = last()?;
            let since = *since as usize;
            if since >= i || now == &Some(*was) {
                return Err("a record that is as it was".into());
            }
            has(since, step, Some(was), &paths[0])?;
            has(i - 1, step, Some(was), &paths[1])?;
            match after {
                Some(p) => has(i, step, now.as_ref(), p)?,
                None if now.is_none() && w.book(i)?.book()?.is_none() => {}
                None => return Err("the book after the last step".into()),
            }
            let case = match (now.is_some_and(|n| n.outcome != was.outcome), w.by[since].0 == epoch) {
                (true, true) => AuditCase::BothIncompatibleStatements,
                (true, false) => AuditCase::StatementAgainstInheritedRecord,
                (false, true) => AuditCase::MissingRecordAtStatementDigest,
                (false, false) => AuditCase::RecordLostAcrossEpoch,
            };
            verdict(case, epoch, table, signers, vec![])
        }
        Fault::Late { step, record, before, after } => {
            let deadline = lane.filter(|l| l.0 == step).ok_or("another step's record, which this deadline is not for")?.1;
            let (i, epoch, table, signers) = last()?;
            // The step names a statement of this instance from before the line, so no state up to that one has a record of it.
            match (i.checked_sub(1), before) {
                (Some(b), Some(p)) => has(b, step, None, p)?,
                (None, None) => {}
                _ => return Err("the book before the last step".into()),
            }
            has(i, step, Some(record), after)?;
            if in_time(record, deadline) && in_batch(&w, i, record.slot)? {
                return Err("an outcome in its time".into());
            }
            verdict(AuditCase::WrongHeightAgainstDeadline, epoch, table, signers, vec![])
        }
    }
}

/// Whether the first arbiter writes this record on the right side of the deadline: a commit before it, a fail from it on.
pub fn in_time(r: &Record, deadline: u64) -> bool {
    match r.outcome {
        Outcome::Commit => r.slot < deadline,
        Outcome::Fail => r.slot >= deadline,
    }
}

/// Of two records of one step that `of` was heard to say, one a commit and one a fail: the conviction that they are, and its verdict.
pub fn disagreement(of: &Instance, step: &Root, x: &Said, y: &Said) -> Result<(Conviction, Verdict), String> {
    if x.check(of, step)?.outcome == y.check(of, step)?.outcome {
        return Err("no disagreement".into());
    }
    let parted = x.line.steps.iter().zip(&y.line.steps).position(|(a, b)| a.certified.named.statement != b.certified.named.statement);
    // Along one line there is one record, so the shorter is not the beginning of the longer.
    let i = parted.ok_or("one line with two records")?;
    let line = Line { steps: x.line.steps[..i].to_vec(), turns: x.line.turns.clone() };
    let c = Conviction { line, fault: Fault::Twice { a: x.line.steps[i].certified.clone(), b: y.line.steps[i].certified.clone(), head: None } };
    let v = judge(of, None, &c)?;
    Ok((c, v))
}
