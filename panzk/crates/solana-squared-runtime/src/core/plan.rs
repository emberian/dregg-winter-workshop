// SPDX-License-Identifier: AGPL-3.0-or-later
//! Order proof work, never the ledger's actions. A position always refers to
//! the original claim list. Only the companion and number left change.

use super::{Claim, Inside, Root, closing, fold};
use closing::{Companion, ProgramDemand, ProgramPlan, ProgramRefusal};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Phase {
    First,
    Trade,
    Issue,
    Program,
    Below,
}

impl Inside<'_> {
    pub(crate) fn phase(&self) -> Phase {
        match self {
            Self::Door(_, w) if w.requires_first() => Phase::First,
            Self::Program(_, p) if p.requires_first() => Phase::First,
            Self::Traded { .. } | Self::Cleared { .. } => Phase::Trade,
            Self::Issue(..) => Phase::Issue,
            Self::Program(..) | Self::Door(..) | Self::Directory(..) | Self::NoteBox(..) | Self::Agent(..) | Self::Pending(..) => Phase::Program,
            Self::Below(..) => Phase::Below,
        }
    }

    pub(crate) fn range(&self) -> (usize, usize) {
        match self {
            Self::Traded { first, orders, .. } => (*first, orders.len() + 1),
            Self::Cleared { first, signatures, .. } => (*first, signatures.len() + 1),
            Self::Issue(at, issue) => (*at, issue.count()),
            Self::Door(at, _) | Self::Directory(at, _) | Self::Program(at, _) | Self::Agent(at, _)
            | Self::NoteBox(at, _) | Self::Below(at, _) | Self::Pending(at, ..) => (*at, 1),
        }
    }
}

/// A fixed program closing. Trades, rights issues and child-ledger groups
/// retain their own checks and do not receive a single-program budget.
#[derive(Debug)]
pub struct ProgramBudget {
    pub at: usize,
    pub left: usize,
    pub demand: ProgramDemand,
}

/// Callers can inspect placement and limits without parsing verifier errors.
#[derive(Debug)]
pub enum PlanError {
    Invalid(String),
    Room(ProgramRefusal),
    Program { at: usize, companion: Companion, reason: ProgramRefusal },
}

impl From<String> for PlanError {
    fn from(s: String) -> Self { Self::Invalid(s) }
}

impl From<&str> for PlanError {
    fn from(s: &str) -> Self { Self::Invalid(s.into()) }
}

impl std::fmt::Display for PlanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid(s) => f.write_str(s),
            Self::Room(e) => write!(f, "{e}"),
            Self::Program { at, companion, reason } => write!(f, "program claim {at} beside {companion:?}: {reason}"),
        }
    }
}

pub(crate) struct Plan<'a> {
    pub steps: Vec<Inside<'a>>,
    pub programs: Vec<ProgramBudget>,
}

/// The prover consumes these very steps. An admission preview may substitute
/// a locally installed bound descriptor for a proof that has yet to be made.
pub(crate) fn preflight<'a>(
    mut steps: Vec<Inside<'a>>, inst: &Root, claims: &[Claim], room: &str, keys: &fold::Keys,
) -> Result<Plan<'a>, PlanError> {
    let first = steps.iter().filter(|s| s.phase() == Phase::First).count();
    let budget = ProgramPlan::new(keys, room, first).map_err(PlanError::Room)?;
    // Reject repetitions, including overlaps with a multi-claim group.
    let mut seen = vec![false; claims.len()];
    for step in &steps {
        let (at, count) = step.range();
        let end = at.checked_add(count).ok_or("claim range")?;
        if count == 0 { return Err("empty claim group".into()); }
        let group = seen.get_mut(at..end).ok_or("no such claim")?;
        if group.contains(&true) {
            return Err("the same claim twice".into());
        }
        group.fill(true);
    }
    // The closing of a note box reads the leg after it too, and leaves that one for L1.
    for step in &steps {
        if let Inside::NoteBox(at, by) = step {
            by.check_paired(&claims[*at], claims.get(at + 1))?;
            if seen[at + 1] {
                return Err("the leg after a note box's must stay for L1".into());
            }
        }
    }
    // Stable within each phase, including agents among ordinary programs.
    steps.sort_by_key(Inside::phase);
    let mut left = claims.len();
    let mut programs = Vec::new();
    for (i, step) in steps.iter().enumerate() {
        let (at, count) = step.range();
        left -= count;
        let companion = if i == 0 { Companion::Raw } else { Companion::Closing };
        let claim = &claims[at];
        let demand = match step {
            Inside::Program(_, call) => {
                call.check_node(inst, claim)?;
                budget.program(call, companion)
            }
            Inside::Door(_, work) => {
                work.check(inst, claim)?;
                budget.door(work, companion)
            }
            Inside::Directory(_, work) => {
                work.check(inst, claim)?;
                let (shape, key) = work.bound()?;
                budget.bound(&shape, &key, companion)
            }
            Inside::Pending(_, desc, key) => {
                if !matches!(claim, Claim::Leg { vk, .. } if *vk == key.bound_vk()) {
                    return Err("deferred program for another key".into());
                }
                budget.bound(desc, key, companion)
            }
            // An agent is a local Closes::Bound and a note box a Closes::Paired, with no
            // ProgramCall wire. Each still consumes its claim and changes the next companion.
            Inside::Traded { .. } | Inside::Cleared { .. } | Inside::Issue(..)
            | Inside::Agent(..) | Inside::NoteBox(..) | Inside::Below(..) => continue,
        }.and_then(|d| d.check_left(left).map(|()| d))
            .map_err(|reason| PlanError::Program { at, companion, reason })?;
        programs.push(ProgramBudget { at, left, demand });
    }
    Ok(Plan { steps, programs })
}
