// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whose word was broken, and by whom.
//!
//! **A disagreement** ([`disagreement`]). Two lines of one arbiter with two different entries at one place, both of which pass [`super::line::Said::check`], part at some number: along one line
//! a record never changes. So do two lines on which it went two ways, whatever they show. At the first number at which they differ both statements follow the same one, one table certified both, and who
//! signed both is convicted by its own two signatures ([`Verdict::pairs`]), which is all that L1 needs to take its bond
//! (`Final::conflicts`). Nothing is run again and nobody has to give anything out: the two lines have it all (Lean `CrossInstanceAtomicCommit.disagreement_convicts`, `forks_convict`).
//!
//! **A step that no staker on the rules signs** ([`Fault::Altered`], [`Fault::Late`]). Whoever signs a statement has run its batch on the state before. A batch
//! that takes a record out of the book, writes another over it, or prepares a commit after the deadline or leaves the first view before it, does not run. So every signer of that one statement is
//! convicted. L1 has no such evidence today; an agreement may let the others go on without that arbiter ([`super::Terms::passes_convicted`]).
//!
//! **What does not convict.** Statements of two numbers, whatever they are of: a staker that was away may go on from another line than it once saw locked. A
//! table's stakers signing after their epoch: they sign what others certify. And a commit of one step is never judged by the deadline of another ([`judge`]; Lean `ClosedEpochCrossRoot.wrongHeight_anti_framing`).
//!
//! **Nor does a table that is gone, if it lost its keys.** Lean `ClosedEpochCrossRoot.closed_epochs_are_sound` has this of an instance whose stakers sign the end of their term at a place of its own, with
//! every other key of the term lost before. A [`Final`] is signed with a staker's one key, which stays. So here it rests on the stake of a table that is reached staying on the rules after its term.

use std::collections::BTreeSet;

use dsig_solana_wire::finality::{Final, certified_with};
use dsig_solana_wire::keccak::HostKeccak256;

use super::super::certified::{Certified, Signature, Weights};
use super::super::evidence::Address;
use super::super::step::Root;
use super::book::{Entry, Outcome, Path, Place, Record, place_key};
use super::line::{Instance, Line, Walk, in_batch};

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
    /// Another entry over the record, in the term that shows it.
    BothIncompatibleStatements,
    /// An entry on the wrong side of the deadline, or with a slot that its batch had not.
    WrongHeightAgainstDeadline,
    /// The record gone in the term that shows it.
    MissingRecordAtStatementDigest,
    /// The record gone in a later term.
    RecordLostAcrossEpoch,
    /// Another entry over the record, in a later term.
    StatementAgainstInheritedRecord,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Two statements of the number after the line, both certified by its next table. `head`: the statement that `b` goes on from, where that is not the line's last.
    Twice { a: Certified, b: Certified, head: Option<Final> },
    /// The book has `was` at `place` of `step` after step `since` of the line and after the last but one, and after the last it has `now`. The paths are in these three; none for the
    /// last where the book itself is gone.
    Altered { step: Root, place: Place, since: u32, was: Record, now: Option<Record>, paths: [Path; 2], after: Option<Path> },
    /// The last step of the line writes `record` at `place` of `step`, on the wrong side of the deadline or with a slot that is not its batch's.
    Late { step: Root, place: Place, record: Record, before: Option<Path>, after: Path },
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

/// Judge `c` by what is agreed of the instance `of`. `lane`: the step that is judged, and its deadline in it. What it did to any other record convicts it as well; the deadline is
/// of that step alone.
pub fn judge(of: &Instance, lane: Option<(&Root, u64)>, c: &Conviction) -> Result<Verdict, String> {
    let w = Walk::follow(of, &c.line)?;
    // The last step, the table that certified it, and who signed it.
    let last = || {
        let i = c.line.steps.len().checked_sub(1).ok_or("a line without a statement")?;
        Ok::<_, String>((i, w.by[i].0, w.by[i].1, c.line.steps[i].certified.signers()))
    };
    let has = |i: usize, at: &Root, r: Option<&Record>, p: &Path| {
        let root = w.book(i)?.book()?;
        let is = r.map(Record::to_bytes);
        if root.is_some() && p.root(at, is.as_ref().map(|b| &b[..])) == root { Ok(()) } else { Err(format!("the book after step {i} does not have that")) }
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
        Fault::Altered { step, place, since, was, now, paths, after } => {
            let at = &place_key(step, *place);
            let (i, epoch, table, signers) = last()?;
            let since = *since as usize;
            if since >= i || now == &Some(*was) {
                return Err("a record that is as it was".into());
            }
            has(since, at, Some(was), &paths[0])?;
            has(i - 1, at, Some(was), &paths[1])?;
            match after {
                Some(p) => has(i, at, now.as_ref(), p)?,
                None if now.is_none() && w.book(i)?.book()?.is_none() => {}
                None => return Err("the book after the last step".into()),
            }
            let case = match (now.is_some_and(|n| n.entry != was.entry), w.by[since].0 == epoch) {
                (true, true) => AuditCase::BothIncompatibleStatements,
                (true, false) => AuditCase::StatementAgainstInheritedRecord,
                (false, true) => AuditCase::MissingRecordAtStatementDigest,
                (false, false) => AuditCase::RecordLostAcrossEpoch,
            };
            verdict(case, epoch, table, signers, vec![])
        }
        Fault::Late { step, place, record, before, after } => {
            let at = &place_key(step, *place);
            let deadline = lane.filter(|l| l.0 == step).ok_or("another step's record, which this deadline is not for")?.1;
            let (i, epoch, table, signers) = last()?;
            // The step names a statement of this instance from before the line, so no state up to that one has a record of it.
            match (i.checked_sub(1), before) {
                (Some(b), Some(p)) => has(b, at, None, p)?,
                (None, None) => {}
                _ => return Err("the book before the last step".into()),
            }
            has(i, at, Some(record), after)?;
            if in_time(*place, record, deadline) && in_batch(&w, i, record.slot)? {
                return Err("an entry in its time".into());
            }
            verdict(AuditCase::WrongHeightAgainstDeadline, epoch, table, signers, vec![])
        }
    }
}

/// Whether an arbiter writes this record there on the right side of its deadline (Lean `OnTime`): it is for a commit before it, and leaves the first view from it on.
pub fn in_time(place: Place, r: &Record, deadline: u64) -> bool {
    match (place, r.entry) {
        (Place::Prepare(0), Entry::Vote(Outcome::Commit)) => r.slot < deadline,
        (Place::Enter(1), _) => r.slot >= deadline,
        _ => true,
    }
}

/// Of two lines of the instance `of` that part: the conviction that they do, and its verdict.
pub fn disagreement(of: &Instance, x: &Line, y: &Line) -> Result<(Conviction, Verdict), String> {
    let parted = x.steps.iter().zip(&y.steps).position(|(a, b)| a.certified.named.statement != b.certified.named.statement);
    let i = parted.ok_or("one line, and no disagreement")?;
    let line = Line { steps: x.steps[..i].to_vec(), turns: x.turns.clone() };
    let c = Conviction { line, fault: Fault::Twice { a: x.steps[i].certified.clone(), b: y.steps[i].certified.clone(), head: None } };
    let v = judge(of, None, &c)?;
    Ok((c, v))
}
