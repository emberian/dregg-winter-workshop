// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statement a grant for a producer Flow handover would have to authorize.
//!
//! The operator ceremony and local execution are checked here. Neither
//! supplies the independent proof that the transition was authorized or
//! the observation that L1 finalized that exact statement. There is no
//! conversion from this candidate to a finalized installation.

use super::*;
use crate::again::Script;
use crate::book::{Env, PublicPart, assemble};
use crate::cli::CheckedReshare;

pub(super) struct CheckedGrantCandidate {
    claim: Authorized,
    headers: Vec<Header>,
    staged: Hash,
    commitment: Hash,
}

fn pin(p: &Public) -> Result<Pin, String> {
    let k = p.checks();
    Ok(Pin {
        generation: p.epoch(),
        first: k.first,
        end: k.first.checked_add(u64::from(k.slots)).ok_or("Flow interval overflow")?,
        public: p.digest(),
        epoch_ref: k.epoch_ref(p.epoch(), p.key()),
    })
}

fn bind_cut(h: &mut blake3::Hasher, cut: &Cut) {
    h.update(&cut.next.to_le_bytes()).update(&cut.state).update(&cut.trail);
    h.update(&cut.inbox.to_le_bytes()).update(&cut.link);
}

fn bind_pin(h: &mut blake3::Hasher, pin: &Pin) {
    h.update(&pin.generation.to_le_bytes())
        .update(&pin.first.to_le_bytes())
        .update(&pin.end.to_le_bytes())
        .update(&pin.public)
        .update(&pin.epoch_ref);
}

// Fixed-width values are in wire order. The variable parts start with a
// little-endian u64 count. Retain physical weights even if virtual seats
// would be the same under a different allocation.
pub(super) fn parent_statement(domain: &'static str, policy: &Policy, parent: &Pin) -> blake3::Hasher {
    let mut h = blake3::Hasher::new_derive_key(domain);
    h.update(&policy.roster.to_bytes()).update(&policy.vault_header.to_bytes()).update(&policy.execution);
    bind_cut(&mut h, &policy.genesis);
    h.update(&(policy.owners.len() as u64).to_le_bytes());
    for (owner, stake) in policy.owners.iter().zip(&policy.stakes) {
        h.update(owner).update(&stake.to_le_bytes());
    }
    for root in [policy.stake_root, policy.step, policy.notes] {
        for limb in root {
            h.update(&limb.to_le_bytes());
        }
    }
    h.update(&policy.venue);
    for value in [policy.ladder.base, policy.ladder.step, policy.ladder.size, policy.windows.first, policy.windows.each] {
        h.update(&value.to_le_bytes());
    }
    bind_pin(&mut h, parent);
    h
}

fn statement(policy: &Policy, parent: &Pin, successor: &Pin, ceremony: Hash) -> blake3::Hasher {
    let mut h = parent_statement("solana-squared/independent-flow-grant-input/v1", policy, parent);
    bind_pin(&mut h, successor);
    h.update(&ceremony);
    h
}

// Replay every original public input in a verifier environment. Using
// book::again alone would trust the recorded answers in Script::checks.
// Only the complete public parts are accepted here. A compressed receipt
// for an idle order does not contain those inputs.
fn execute(
    env: &mut Env,
    start: &DeskState,
    roster: &Handoff,
    headers: &[Header],
    scripts: &[Script],
    mut h: blake3::Hasher,
) -> Result<(Cut, panzk_zkvm::solana_squared::Digest, Hash), String> {
    if headers.is_empty() || headers.len() != scripts.len() {
        return Err("missing Flow grant header or execution".into());
    }
    let first = Cut::at(start);
    let cuts = first.through(roster, headers)?;
    bind_cut(&mut h, &first);
    h.update(&start.made);
    h.update(&(headers.len() as u64).to_le_bytes());
    let mut head = start.clone();
    for ((header, script), cut) in headers.iter().zip(scripts).zip(&cuts[1..]) {
        let public = PublicPart::from_bytes(&script.public)?;
        let assembled = panzk_zkvm::checked::here(|| assemble(env, &head, &public, &script.opened, false))?;
        let body = script.to_bytes();
        if assembled.header != *header || assembled.script.to_bytes() != body || Cut::at(&assembled.after) != *cut {
            return Err("execution differs from the Flow grant header or script".into());
        }
        h.update(&header.to_bytes()).update(&(body.len() as u64).to_le_bytes()).update(&body);
        head = assembled.after;
    }
    let last = Cut::at(&head);
    bind_cut(&mut h, &last);
    h.update(&head.made);
    Ok((last, head.made, h.finalize().into()))
}

impl CheckedGrantCandidate {
    pub(super) fn staged(&self) -> Hash { self.staged }
    pub(super) fn commitment(&self) -> Hash { self.commitment }
    pub(super) fn claim(&self) -> &Authorized { &self.claim }
    pub(super) fn headers(&self) -> &[Header] { &self.headers }

    /// The same installed policy, two pins and checked ceremony as the
    /// full candidate, before any header or script is absorbed.
    fn prefix(
        m: &NetworkManifest, h: &History, parent: &Public, next: &Public,
        checked: &CheckedReshare, env: &Env, start: &DeskState,
    ) -> Result<(Policy, Pin, Pin, blake3::Hasher), String> {
        if !h.previous.is_empty() || h.current.pin.generation != 0 || h.start != h.policy.genesis
            || start.to_bytes() != DeskState::genesis(env, m)?.to_bytes()
        {
            return Err("Flow grant does not begin at installed genesis".into());
        }
        let policy = Policy::of(m, &PoolEnv::of(m)?.ok_or("missing Flow pool")?)?;
        let pool = env.pool.as_ref().ok_or("missing verifier pool")?;
        let before = pin(parent)?;
        let after = pin(next)?;
        if policy != h.policy || Policy::of(m, pool)? != policy
            || !env.proved || !env.venues || !env.stakers || env.custody_room
            || env.custody.is_some() || env.seated.is_some() || pool.zero_leak_clearing
            || env.instance != policy.roster.instance || env.inst != policy.step
            || env.roster != policy.roster || env.members != policy.owners || env.stakes != policy.stakes
            || env.execution_digest != policy.execution || before != h.current.pin
            || pool.flow_key.as_ref() != Some(parent.key()) || pool.flow_checks.as_ref() != Some(parent.checks())
            || pool.flow_seating != h.current.pool.flow_seating
        {
            return Err("wrong independent Flow installation or verifier".into());
        }
        if h.start != Cut::at(start) || h.start.next != before.first
            || before.end != after.first || before.generation.checked_add(1) != Some(after.generation)
            || parent.key().matrix_seed != next.key().matrix_seed || parent.key().b_agg != next.key().b_agg
        {
            return Err("wrong predecessor interval or replacement key".into());
        }
        let ceremony = checked.check(m, parent, next)?;
        Window::checked(&policy, before, parent, h.current.pool.clone())?;
        Window::checked(&policy, after, next, h.current.pool.clone())?;
        let hash = statement(&policy, &before, &after, ceremony);
        Ok((policy, before, after, hash))
    }

    pub(super) fn stage(
        m: &NetworkManifest, h: &History, parent: &Public, next: &Public,
        checked: &CheckedReshare, env: &Env, start: &DeskState,
    ) -> Result<Hash, String> {
        let (_, _, _, h) = Self::prefix(m, h, parent, next, checked, env, start)?;
        Ok(h.finalize().into())
    }

    /// The first independent successor starts at the actual genesis.
    /// Use a dedicated verifier environment. Reassembly may warm its
    /// caches, and never writes the running node's state or pool.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check(
        m: &NetworkManifest, h: &History, parent: &Public, next: &Public,
        checked: &CheckedReshare, env: &mut Env, start: &DeskState,
        headers: &[Header], scripts: &[Script],
    ) -> Result<Self, String> {
        let (policy, before, after, hash) = Self::prefix(m, h, parent, next, checked, env, start)?;
        if before.end.checked_sub(before.first) != Some(headers.len() as u64) {
            return Err("wrong Flow header count".into());
        }
        let staged = hash.finalize().into();
        let (boundary, made, commitment) = execute(env, start, &policy.roster, headers, scripts, hash)?;
        if boundary.next != after.first {
            return Err("Flow grant ends outside the proposed cut".into());
        }
        let claim = Authorized { policy, parent: before, successor: after, start: h.start, boundary, made };
        Ok(Self { claim, headers: headers.to_vec(), staged, commitment })
    }
}

#[path = "authorization/tests.rs"]
mod tests;

pub(super) use tests::exercise;
