//! `CallAuth`, `Clause`, `Outcome`, `CallRecord` and the admission `callClause`.

use dregg_authmesh::{AuthGrant, DischargeToken, Target};
use dregg_authmesh::word::{SpendClause, SpendWords, spend_clause};

use crate::capability::{Capability, HoleView, PreparedCapability};
use crate::keccak;
use crate::wire::{framed, le8};

/// What authorizes one call (`PanZk.ToolCall.CallAuth`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallAuth {
    /// The caller: the holder of the presented grant.
    pub agent: u64,
    /// The authority the call acts for: the grant's root.
    pub root: u64,
    /// The presented grant's public statement.
    pub grant: AuthGrant,
    /// The discharge tokens presented for the grant's third-party caveats (their tags are checked
    /// by Authmesh's verifier; the broker consumes each one-shot key once).
    pub discharges: Vec<DischargeToken>,
    /// [`Capability::digest`] of the capability called.
    pub capability: [u8; 32],
    /// The caller's slot fills as the verifier sees them, in the caller's order.
    pub args: Vec<(Vec<u8>, HoleView)>,
    /// The grant's meter before the call.
    pub spent: u64,
    /// The era the call was decided at.
    pub era: u64,
}

impl CallAuth {
    /// `CallAuth.bytes`.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        le8(&mut out, self.agent);
        le8(&mut out, self.root);
        framed(&mut out, &self.grant.bytes());
        le8(&mut out, self.discharges.len() as u64);
        for d in &self.discharges {
            framed(&mut out, &d.bytes());
        }
        framed(&mut out, &self.capability);
        le8(&mut out, self.args.len() as u64);
        for (name, view) in &self.args {
            framed(&mut out, name);
            view.write(&mut out);
        }
        le8(&mut out, self.spent);
        le8(&mut out, self.era);
        out
    }

    /// `CallAuth.digest`: the `auth` the witnessed call's context commits to.
    pub fn digest(&self) -> [u8; 32] {
        keccak(b"toolcall/auth/v1", &self.bytes())
    }
}

/// Why a call was refused (`PanZk.ToolCall.Clause`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Clause {
    /// The presentation did not verify, or its grant is not the caller's from the root.
    Presentation,
    /// No capability with the record's digest.
    Capability,
    Expired,
    /// The grant's scope does not cover the capability (another host or call shape).
    Scope,
    /// The grant does not permit the capability's method.
    Operation,
    /// The price does not fit what is left of the grant's slice.
    Budget,
    /// The grant waits on a third party.
    Caveat,
    UnknownSlot(Vec<u8>),
    DuplicateSlot(Vec<u8>),
    MissingSlot(Vec<u8>),
}

impl Clause {
    /// `Clause.code`; the first four are `spendClause64`'s.
    pub fn code(&self) -> u8 {
        match self {
            Clause::Expired => 1,
            Clause::Scope => 2,
            Clause::Operation => 3,
            Clause::Budget => 4,
            Clause::Caveat => 5,
            Clause::UnknownSlot(_) => 6,
            Clause::DuplicateSlot(_) => 7,
            Clause::MissingSlot(_) => 8,
            Clause::Presentation => 9,
            Clause::Capability => 10,
        }
    }

    /// `Clause.bytes`.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = vec![self.code()];
        if let Clause::UnknownSlot(n) | Clause::DuplicateSlot(n) | Clause::MissingSlot(n) = self {
            framed(&mut out, n);
        }
        out
    }
}

impl core::fmt::Display for Clause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = |n: &[u8]| String::from_utf8_lossy(n).into_owned();
        match self {
            Clause::Presentation => write!(f, "presentation: the grant is not the caller's from the root"),
            Clause::Capability => write!(f, "capability: no capability with this digest"),
            Clause::Expired => write!(f, "expired: the grant expired before the call's era"),
            Clause::Scope => write!(f, "scope: the grant does not cover this host or call"),
            Clause::Operation => write!(f, "operation: the grant does not permit this method"),
            Clause::Budget => write!(f, "budget: the price does not fit what is left of the grant's slice"),
            Clause::Caveat => write!(f, "caveat: the grant waits on a third party"),
            Clause::UnknownSlot(n) => write!(f, "unknown slot: the capability has no slot {:?}", name(n)),
            Clause::DuplicateSlot(n) => write!(f, "duplicate slot: {:?} is filled twice", name(n)),
            Clause::MissingSlot(n) => write!(f, "missing slot: {:?} is not filled", name(n)),
        }
    }
}

/// What became of a call (`PanZk.ToolCall.Outcome`). A witnessed call is named by its statement
/// (the record's bytes carry `Run.callDigest` of it) and the opening of its context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Witnessed { statement: Vec<u8>, run: [u8; 32], index: u64, prev: [u8; 32] },
    Refused(Clause),
}

impl Outcome {
    /// `Outcome.bytes`.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Outcome::Witnessed { statement, run, index, prev } => {
                out.push(0);
                framed(&mut out, &keccak(b"", statement));
                framed(&mut out, run);
                le8(&mut out, *index);
                framed(&mut out, prev);
            }
            Outcome::Refused(c) => {
                out.push(1);
                out.extend_from_slice(&c.bytes());
            }
        }
        out
    }
}

/// The record of one call in the agent's journal (`PanZk.ToolCall.CallRecord`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallRecord {
    pub auth: CallAuth,
    pub outcome: Outcome,
}

impl CallRecord {
    /// `CallRecord.digest`.
    pub fn digest(&self) -> [u8; 32] {
        let mut msg = Vec::new();
        framed(&mut msg, &self.auth.bytes());
        msg.extend_from_slice(&self.outcome.bytes());
        keccak(b"toolcall/record/v1", &msg)
    }

    /// `CallRecord.words`: the digest as four little-endian words, what an entry of the agent's
    /// cell publishes for the call.
    pub fn words(&self) -> [u64; 4] {
        let d = self.digest();
        core::array::from_fn(|k| u64::from_le_bytes(d[8 * k..8 * k + 8].try_into().expect("eight bytes")))
    }
}

/// `PanZk.WitnessedCall.Run.context`: the 32-byte `context` a witnessed call's statement signs,
/// for the call at `index` of run `run` after the statement whose digest is `prev`, authorized
/// by `auth` ([`CallAuth::digest`]).
pub fn witnessed_context(run: &[u8; 32], index: u64, prev: &[u8; 32], auth: &[u8; 32]) -> [u8; 32] {
    let mut msg = Vec::with_capacity(104);
    msg.extend_from_slice(run);
    msg.extend_from_slice(&index.to_le_bytes());
    msg.extend_from_slice(prev);
    msg.extend_from_slice(auth);
    keccak(b"witnessed-call/context/v1", &msg)
}

/// The action an agent tags when it presents its grant for a call (the `action` of an Authmesh
/// `Presentation`, a 50-byte TurboSHAKE256 digest): the capability, the slot views as the record
/// carries them, and the call's place in its run. A tag on it is good for this call only, and a
/// receiver recomputes it from the record.
pub fn presentation_action(capability: &[u8; 32], args: &[(Vec<u8>, HoleView)], run: &[u8; 32], index: u64, prev: &[u8; 32]) -> dregg_authmesh::Digest50 {
    let mut a = Vec::new();
    framed(&mut a, capability);
    le8(&mut a, args.len() as u64);
    for (name, view) in args {
        framed(&mut a, name);
        view.write(&mut a);
    }
    dregg_authmesh::digest50(b"toolcall.presentation.v1", &[&a, run, &index.to_le_bytes(), prev])
}

/// The first name of a list that occurs again after it (`firstDup`).
fn first_dup(names: &[&[u8]]) -> Option<Vec<u8>> {
    names.iter().enumerate().find(|(i, n)| names[i + 1..].contains(n)).map(|(_, n)| n.to_vec())
}

/// `argsClause`.
fn args_clause(cap: &Capability, args: &[(Vec<u8>, HoleView)]) -> Result<(), Clause> {
    if let Some((n, _)) = args.iter().find(|(n, _)| cap.slot_hole(n).is_none()) {
        return Err(Clause::UnknownSlot(n.clone()));
    }
    let names: Vec<&[u8]> = args.iter().map(|(n, _)| n.as_slice()).collect();
    if let Some(n) = first_dup(&names) {
        return Err(Clause::DuplicateSlot(n));
    }
    if let Some((n, _)) = cap.slots.iter().find(|(n, _)| !names.contains(&n.as_slice())) {
        return Err(Clause::MissingSlot(n.clone()));
    }
    Ok(())
}

/// `dischargesOk`: every caveat of the grant is discharged for the agent on the capability by a
/// presented token bound to no call, every token is live at the call's era, and no two share a
/// one-shot key.
fn discharges_ok(a: &CallAuth, object: Target) -> bool {
    let fresh = a.discharges.iter().enumerate().all(|(i, d)| a.discharges[..i].iter().all(|e| e.key() != d.key()));
    a.grant.discharged(a.agent, object, None, &a.discharges) && a.discharges.iter().all(|d| a.era <= d.expiry_era) && fresh
}

/// **`callClause`**: `Ok` admits the call `a` on `cap`; otherwise the first clause that does not
/// hold, in the order the Lean definition checks them (`callClause_eq_none_iff`,
/// `callClause_some_fails`). The spend clauses are the linked `spendClause64`
/// (`spendClause64_code`).
pub fn call_clause(cap: &Capability, a: &CallAuth) -> Result<(), Clause> {
    let (digest, object) = cap.identity();
    decide(cap, digest, object, a)
}

impl PreparedCapability {
    /// The same first refusal as [`call_clause`], using the registered identity.
    pub fn call_clause(&self, a: &CallAuth) -> Result<(), Clause> {
        decide(self.capability(), self.digest(), self.object(), a)
    }
}

fn decide(cap: &Capability, digest: [u8; 32], object: Target, a: &CallAuth) -> Result<(), Clause> {
    if a.capability != digest {
        return Err(Clause::Capability);
    }
    if a.grant.holder != a.agent || a.grant.root != a.root {
        return Err(Clause::Presentation);
    }
    let bit = cap.op().ok_or(Clause::Operation)?;
    let words = SpendWords { scope: a.grant.scope, ops_mask: a.grant.ops_mask, cap: a.grant.cap, expiry_era: a.grant.expiry_era };
    spend_clause(&words, a.era, object, bit as u64, a.spent, cap.price).map_err(|c| match c {
        SpendClause::Expired => Clause::Expired,
        SpendClause::Scope => Clause::Scope,
        SpendClause::Operation => Clause::Operation,
        SpendClause::Budget => Clause::Budget,
    })?;
    if !discharges_ok(a, object) {
        return Err(Clause::Caveat);
    }
    args_clause(cap, &a.args)
}
