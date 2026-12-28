// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only checks of the inputs to an independent Flow transition.
//! No live constructor for Authorized or Finalized exists. The producer vault's
//! header trail can locate a cut. Neither the trail, a producer certificate,
//! SSQROT01, a ceremony transcript nor a hash supplied with it installs keys.
//!
//! The candidate binds both pins, the ceremony and each full execution.
//! The bridge can separately confirm the settled interval. Its settlement
//! carries no grant commitment. The fixture supplies the two missing
//! acceptance witnesses and rechecks the retained ceremony after restart.
//! Original checked inputs remain necessary, including empty batches.

use super::{Common, Deal, Holding, PoolEnv, compatible, read_flow};
use crate::book::DeskState;
use crate::config::{NetworkManifest, RoleConfig, RoleKind, load_ed25519_signing_key};
use crate::flow_member::checked_deal;
use crate::l1::L1VaultSnapshot;
use crate::terms::Shares;
use dsig_solana_wire::{bridge_vault::{Handoff, Header}, finality::certified_with, keccak::HostKeccak256};
use panzk_zkvm::solana_squared::{
    blind_seq::{Committee, Weights},
    flow_handover::ceremony::Public,
    flow_keeper::FlowLadder,
    operator::roster_root,
    shielded_amm::flow_venue,
    step::Root,
};
use std::path::Path;

#[path = "flow_successor/authorization.rs"]
mod authorization;
use authorization::CheckedGrantCandidate;

#[path = "flow_register/owners.rs"]
mod owners;

#[cfg(feature = "litesvm-backend")]
#[path = "flow_successor/finality.rs"]
mod finality;

// Compare authenticated openings only. Signer installation, parent consumption
// and the rule selecting this proposal are independent.
#[cfg(feature = "litesvm-backend")]
fn eligible(
    execution: &finality::SettledExecution<'_>,
    pinned: &super::register::Installation,
    votes: &[super::register::Vote],
    public: &[u8],
) -> Option<u64> {
    if execution.through().number >= execution.candidate().claim().successor.end {
        return None;
    }
    anchored_at(execution, pinned, votes, public)
}

// Historical replay also needs the exact register. This number identifies
// the first post-anchor batch even when its proof window has since closed.
#[cfg(feature = "litesvm-backend")]
fn anchored_at(
    execution: &finality::SettledExecution<'_>,
    pinned: &super::register::Installation,
    votes: &[super::register::Vote],
    public: &[u8],
) -> Option<u64> {
    let candidate = execution.candidate();
    let g = candidate.claim();
    let p = &g.policy;
    let n = g.boundary.next;
    if execution.at_cut().number != n || execution.through().number <= n
        || pinned.generation != g.parent.generation || pinned.parent != g.parent.public
        || pinned.step != p.step || pinned.vault != p.roster.instance
        || pinned.owners.iter().map(|x| x.0).ne(p.owners.iter().copied())
        || pinned.weights.of != p.stakes
        || pinned.weights.total != p.stakes.iter().try_fold(0u64, |a, b| a.checked_add(*b))?
        || g.parent.end != n || g.successor.first != n
    {
        return None;
    }
    let old = execution.header(n.checked_sub(1)?)?;
    let anchor = execution.header(n)?;
    if old.post_state != g.boundary.state || anchor.trail != g.boundary.trail
        || old.inbox != g.boundary.inbox || old.inbox_chain != g.boundary.link
    {
        return None;
    }
    let proposal = super::register::Proposal { staged: candidate.staged(), cut: n, end: g.successor.end };
    // Only one ordinary zero-value, one-time-signed transaction in
    // the extra header. No other public or sealed orders use sequence n.
    use crate::book::PublicPart;
    use crate::wire::{AcrossProof, MempoolAction};
    use panzk_zkvm::solana_squared::step::{chain, home_of};
    if PublicPart::digest(public) != execution.anchor_public()? { return None; }
    let body = PublicPart::from_bytes(public).ok()?;
    let [item] = &body.items[..] else { return None };
    let MempoolAction::AcrossInstances { salt, legs, fee: 0 } = &item.action else { return None };
    let scope = pinned.scope()?;
    let value = chain(&[proposal.stage(scope), dsig_solana_wire::claim_run::dg(&candidate.commitment())]);
    if *salt != value || item.seed_hex.is_some() || item.paid_hex.is_some() || votes.len() != legs.len() { return None; }
    for (leg, vote) in legs.iter().zip(votes) {
        let vk = pinned.owners.get(vote.index as usize)?.1;
        if leg.account != home_of(&vk, None, &scope, u64::from(vote.index))
            || leg.commitment != value || (leg.lamports, leg.asset, leg.amount) != (0, 0, 0)
            || !matches!(leg.shown, AcrossProof::OneTime(_))
        {
            return None;
        }
    }
    let allowed = PublicPart { slot: anchor.tip.slot, inbox: old.inbox, prices: body.prices,
        items: body.items, ..PublicPart::default() };
    if allowed.to_bytes() != public { return None; }
    pinned.first_after(proposal, candidate.commitment(), old, anchor, votes)
}

type Hash = [u8; 32];

/// Deliberately limited to the unchanged, weighted producer roster. Even a
/// new table inducing identical seat counts requires a separate transition.
#[derive(Clone, PartialEq, Eq)]
struct Policy {
    roster: Handoff,
    vault_header: Handoff,
    execution: Hash,
    genesis: Cut,
    owners: Vec<Hash>,
    stakes: Vec<u64>,
    stake_root: Root,
    step: Root,
    notes: Root,
    venue: Hash,
    ladder: FlowLadder,
    windows: Shares,
}

impl Policy {
    fn of(m: &NetworkManifest, pool: &PoolEnv) -> Result<Self, String> {
        let producers = m.producers.as_ref().ok_or("no producers")?;
        let roster = m.handoff()?;
        let owners = m.member_pubkeys()?;
        let stakes = m.stakes();
        if m.custody.is_some() || m.execution.custody_room() || m.forced_windows.is_some()
            || pool.zero_leak_clearing || roster.instance != m.vault_address()? || roster.epoch != 0
            || owners != producers.keys()? || owners.len() != roster.committee_size as usize
            || m.members.iter().enumerate().any(|(i, member)| member.index as usize != i)
            || owners.iter().collect::<std::collections::BTreeSet<_>>().len() != owners.len()
            || stakes.contains(&0) || roster_root(&owners, &stakes) != roster.members_root
        {
            return Err("wrong independent producer network".into());
        }
        Committee::staked(roster, &owners, &stakes, m.ticket_bits, &m.member_registrations()?)
            .map_err(crate::book::why)?;
        // Fixture policy only. Neither the producer header epoch (always
        // zero here) nor max_seqs_per_epoch sets a reshare's width.
        let first = m.vault_shares().first;
        let ledger = m.genesis_ledger()?;
        let genesis = Cut { next: 0, state: ledger.commitment(), trail: [0; 32], inbox: ledger.inbox, link: [0; 32] };
        Ok(Self {
            vault_header: Handoff::from_body(roster.instance, &m.vault_committee()?),
            execution: crate::l1::execution_name(m)?, genesis,
            roster, owners, stakes, stake_root: producers.stakes()?.root(),
            step: m.step_chain()?.instance(), notes: pool.notes,
            venue: flow_venue(&pool.shielded), ladder: pool.ladder,
            windows: Shares { first, each: first },
        })
    }

    fn vault(&self, v: &L1VaultSnapshot) -> bool {
        !v.frozen && v.roster == crate::l1::BridgeHandoffWire::from_handoff(&self.vault_header)
            && v.execution == self.execution && v.inbox <= v.deposits_total_count
    }

    // The restart cache may still hold a pre-conviction table. Compare
    // the actual voting snapshot at the cut, not just the seat rounding.
    fn voters(&self, v: &L1VaultSnapshot, epoch: u64, w: &Weights) -> bool {
        let mut table = v.tables.iter().filter(|t| t.epoch == epoch);
        let Some(t) = table.next() else { return false };
        if table.next().is_some() || t.root != self.stake_root || t.total != w.total || t.left != w.total {
            return false;
        }
        // The L1 reader enumerates an epoch range once per staker.
        // Reject ambiguous duplicate entries even if a cache coalesces them.
        let mut seen = std::collections::BTreeSet::new();
        for voter in &v.voters {
            for &(e, stake) in &voter.weights {
                if e != epoch || stake == 0 { continue }
                let Some(i) = self.owners.iter().position(|key| key == &voter.key) else { return false };
                if !seen.insert(i) || self.stakes[i] != stake { return false }
            }
        }
        seen.len() == self.owners.len()
    }

    fn permits(&self, w: &Weights) -> bool {
        w.of == self.stakes && self.stakes.iter().try_fold(0u64, |a, b| a.checked_add(*b)) == Some(w.total)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Cut {
    next: u64,
    state: [u8; 50],
    trail: Hash,
    inbox: u64,
    link: Hash,
}

impl Cut {
    fn at(head: &DeskState) -> Self {
        Self {
            next: head.seq, state: head.ledger.commitment(), trail: head.trail,
            inbox: head.ledger.inbox, link: head.inbox_chain,
        }
    }

    /// Replay already checked headers. The grant must separately authenticate
    /// both ends and the body executions. An equal final root is insufficient.
    fn through(mut self, roster: &Handoff, rows: &[Header]) -> Result<Vec<Self>, String> {
        let mut cuts = vec![self];
        for h in rows {
            if h.instance != roster.instance || h.epoch != roster.epoch
                || h.seq != self.next || h.trail != self.trail || h.prev_state != self.state
                || h.inbox < self.inbox || (h.inbox == self.inbox && h.inbox_chain != self.link)
            {
                return Err("discontinuous producer history".into());
            }
            self = Self {
                next: self.next.checked_add(1).ok_or("logical header overflow")?,
                state: h.post_state, trail: h.leaves(&HostKeccak256), inbox: h.inbox, link: h.inbox_chain,
            };
            cuts.push(self);
        }
        Ok(cuts)
    }

    fn settled(&self, v: &L1VaultSnapshot) -> bool {
        !v.frozen && v.seq == self.next && v.trail == self.trail && v.state == self.state
            && v.inbox == self.inbox && v.inbox_chain == self.link
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Pin {
    generation: u64,
    first: u64,
    end: u64,
    public: Hash,
    epoch_ref: Hash,
}

#[derive(Clone)]
struct Window {
    pin: Pin,
    pool: PoolEnv,
}

impl Window {
    fn checked(policy: &Policy, pin: Pin, public: &Public, mut pool: PoolEnv) -> Result<Self, String> {
        let (key, checks) = (public.key(), public.checks());
        let deal = checked_deal(policy.windows, pin.generation, policy.owners.len(), &policy.stakes, 0, key, checks)?;
        if public.instance() != policy.roster.instance || public.epoch() != pin.generation
            || pin.first != checks.first || checks.first.checked_add(u64::from(checks.slots)) != Some(pin.end)
            || pin.public == [0; 32] || pin.public != public.digest() || pin.epoch_ref != deal.epoch_ref
            || deal.seating.seats.iter().all(|&n| n == 1)
        {
            return Err("wrong independent Flow commitment".into());
        }
        pool.flow_key = Some(key.clone());
        pool.flow_checks = Some(checks.clone());
        pool.flow_seating = Some(deal.seating);
        Deal::of(&pool)?.proofs(pin.first)?.ok_or("unproved Flow window")?;
        Ok(Self { pin, pool })
    }

    /// Use the existing local role's key and position. Staged files
    /// cannot choose an identity. The operator still chooses the bundle.
    fn local(&self, policy: &Policy, role: &RoleConfig, file: &Path) -> Result<Holding, String> {
        let owner = role.member_index.ok_or("missing local committee position")?;
        let key = load_ed25519_signing_key(role.secret_key_file.as_ref().ok_or("missing local signing key")?)?;
        if role.role != RoleKind::Committee || policy.owners.get(owner as usize) != Some(&key.verifying_key().to_bytes()) {
            return Err("another Flow owner".into());
        }
        read_flow(file, owner, &Deal::of(&self.pool)?)
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Authorized {
    policy: Policy,
    parent: Pin,
    successor: Pin,
    start: Cut,
    boundary: Cut,
    // Header and script history authenticated by the external grant.
    made: panzk_zkvm::solana_squared::Digest,
}

/// The same proved installation observed at finality. A locally validated
/// proposal may justify waiting but can never supply this witness.
// These two values must be supplied independently of the checked candidate.
// The test harness simulates that acceptance. The bridge's current settlement
// does not record a grant commitment.
struct Finalized(Authorized, Hash);

/// Public material only. An old receipt needs neither a fresh release nor
/// a surviving secret. A restarted observer rechecks every archived step.
struct History {
    policy: Policy,
    start: Cut,
    current: Window,
    previous: Vec<Window>,
}

impl History {
    fn genesis(m: &NetworkManifest, policy: Policy, pin: Pin, public: &Public) -> Result<Self, String> {
        let pool = PoolEnv::of(m)?.ok_or("missing genesis Flow pool")?;
        if policy != Policy::of(m, &pool)? || pin.generation != 0
            || pool.flow_key.as_ref() != Some(public.key()) || pool.flow_checks.as_ref() != Some(public.checks())
        {
            return Err("genesis does not match installed Flow policy".into());
        }
        let current = Window::checked(&policy, pin, public, pool)?;
        Ok(Self { start: policy.genesis, policy, current, previous: vec![] })
    }

    fn prepare(&self, grant: Option<&Authorized>, checked: &CheckedGrantCandidate,
        headers: &[Header], public: &Public) -> Result<Pending, String> {
        let g = grant.ok_or("no independent Flow authorization")?;
        let old = self.current.pin;
        if g.policy != self.policy || g.parent != old || g.start != self.start
            || old.generation.checked_add(1) != Some(g.successor.generation)
            || old.end != g.successor.first || g.boundary.next != old.end
            || old.end.checked_sub(old.first) != Some(headers.len() as u64)
        {
            return Err("wrong Flow predecessor, successor or cut".into());
        }
        let cuts = self.start.through(&self.policy.roster, headers)?;
        if cuts.last() != Some(&g.boundary) {
            return Err("wrong Flow boundary".into());
        }
        let key = Deal::of(&self.current.pool)?.key;
        if key.matrix_seed != public.key().matrix_seed || key.b_agg != public.key().b_agg {
            return Err("Flow reshare changed the encryption key".into());
        }
        if checked.claim() != g || checked.headers() != headers {
            return Err("Flow grant does not describe this checked handover".into());
        }
        let window = Window::checked(&self.policy, g.successor, public, self.current.pool.clone())?;
        let digests = headers.iter().map(|h| h.digest(&HostKeccak256)).collect();
        Ok(Pending { grant: g.clone(), commitment: checked.commitment(), window, cuts, digests, installed: false })
    }

    fn install(&mut self, pending: &mut Pending, finality: Option<&Finalized>, c: &mut Common,
        head: &DeskState) -> Result<(), String>
    {
        let g = &pending.grant;
        if !finality.is_some_and(|f| &f.0 == g && f.1 == pending.commitment) || g.policy != self.policy
            || self.current.pin != g.parent || self.start != g.start
            || !pending.waits_at(c, head) || !pending.settled(c)
        {
            return Err("no matching finalized independent Flow installation".into());
        }
        let pool = c.env.pool.as_mut().ok_or("no Flow pool")?;
        pool.flow_key.clone_from(&pending.window.pool.flow_key);
        pool.flow_checks.clone_from(&pending.window.pool.flow_checks);
        pool.flow_seating.clone_from(&pending.window.pool.flow_seating);
        self.previous.push(std::mem::replace(&mut self.current, pending.window.clone()));
        self.start = g.boundary;
        pending.installed = true;
        Ok(())
    }

    fn live(&self, seq: u64, weights: &Weights) -> Result<Deal<'_>, String> {
        let deal = Deal::of(&self.current.pool)?;
        if !self.policy.permits(weights) || !compatible(deal.seating, weights, false)
            || !crate::inputs::pool_opens_sums_at(&self.current.pool, seq)
        {
            return Err("no live independent Flow deal".into());
        }
        Ok(deal)
    }

    fn verify_receipt(&self, seq: u64, owner: u32, sum: &super::FlowBatchAggregate,
        raw: &[u8], proof: Option<&[u8]>) -> Result<(), String>
    {
        if sum.venue_id != self.policy.venue {
            return Err("Flow receipt for a different venue".into());
        }
        let w = self.previous.iter().chain([&self.current]).find(|w| (w.pin.first..w.pin.end).contains(&seq))
            .ok_or("no authenticated Flow history for this receipt")?;
        Deal::of(&w.pool)?.verify(owner, seq, sum, raw, proof).map(|_| ())
    }
}

/// Only for fresh requests, after retry_flow. This token neither consumes
/// the request nor admits it. Repeat normal admission after installation.
pub(in crate::core) struct Pending {
    grant: Authorized,
    commitment: Hash,
    window: Window,
    cuts: Vec<Cut>,
    digests: Vec<Hash>,
    installed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::core) enum SuccessorStatus {
    Staged,
    Waiting,
    Active,
    Failed,
}

impl Pending {
    // Recheck archived statements even when their files survived. In this
    // fixture the producer vault has certified exactly the closing block.
    // A later tip would need an authenticated suffix back to this cut.
    fn settled(&self, c: &Common) -> bool {
        let (Some(v), Some(f), Some(chain)) = (&c.l1, &c.finals, &c.chain) else { return false };
        let Some(mut before) = f.statement(self.grant.start.next) else { return false };
        let Some(cuts) = self.cuts.get(1..) else { return false };
        if cuts.len() != self.digests.len() { return false }
        for (cut, digest) in cuts.iter().zip(&self.digests) {
            let Some(cert) = f.certified(cut.next) else { return false };
            let Some(by) = chain.weights(certified_with(&before)) else { return false };
            if cert.named.header != *digest || !cert.named.holds() || cert.check(&before, &by).is_err() {
                return false;
            }
            before = cert.named.statement;
        }
        self.grant.boundary.settled(v) && v.certified.as_ref().is_some_and(|tip|
            tip.statement() == Some(before) && tip.table_epoch == certified_with(&before))
    }

    pub(in crate::core) fn waits_at(&self, c: &Common, head: &DeskState) -> bool {
        self.status(c, head) == SuccessorStatus::Waiting
    }

    pub(in crate::core) fn status(&self, c: &Common, head: &DeskState) -> SuccessorStatus {
        use SuccessorStatus::*;
        let g = &self.grant;
        let p = &g.policy;
        let Some(pool) = c.env.pool.as_ref() else { return Failed };
        let Ok(deal) = Deal::of(pool) else { return Failed };
        let Some(w) = c.weighed_then(head.seq) else { return Failed };
        let Some(v) = c.l1.as_ref() else { return Failed };
        let pin = if self.installed { g.successor } else { g.parent };
        if !p.vault(v) || c.env.custody.is_some() || c.env.seated.is_some()
            || !c.env.proved || !c.env.venues || !c.env.stakers || c.env.custody_room
            || c.execution != p.execution || c.env.execution_digest != p.execution
            || c.env.shares.epoch_of(head.seq) != p.roster.epoch
            || c.env.instance != p.roster.instance || c.env.inst != p.step
            || c.env.roster != p.roster || c.com.roster != p.roster
            || c.roster != p.owners || c.env.members != p.owners || c.env.stakes != p.stakes
            || pool.notes != p.notes || pool.ladder != p.ladder || flow_venue(&pool.shielded) != p.venue
            || deal.price_only || !deal.checks.is_some_and(|k| k.epoch_ref(pin.generation, deal.key) == pin.epoch_ref)
            || Some(deal.seating) != self.window.pool.flow_seating.as_ref()
            || !p.permits(&w) || !compatible(deal.seating, &w, false)
        {
            return Failed;
        }
        let here = Cut::at(head);
        if here == g.boundary {
            let Some(cert) = c.finals.as_ref().and_then(|f| f.certified(here.next)) else { return Failed };
            if head.made != g.made || self.digests.last() != Some(&cert.named.header)
                || !p.voters(v, certified_with(&cert.named.statement), &w)
            {
                return Failed;
            }
        }
        if self.installed {
            // This token concerns only the handoff. Later requests use
            // ordinary admission, never an old pending token.
            return if here == g.boundary && self.settled(c) { Active } else { Failed };
        }
        if v.seq > here.next || !self.cuts.iter().any(|cut| cut.settled(v)) || !self.cuts.contains(&here) {
            return Failed;
        }
        if here == g.boundary { Waiting } else { Staged }
    }
}

#[path = "flow_queue.rs"]
mod queue;

#[path = "flow_successor_tests.rs"]
mod tests;
