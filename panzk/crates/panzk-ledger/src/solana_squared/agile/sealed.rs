// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sealed deferrals of the member-checked account. No network takes them: a vault settles by proofs, and
//! the node refuses `AgileCreate` and `AgileMove`. The deferral that a proof can settle is `AgileMove::Defer`
//! of [`super::super::step::agile_book`].
//!
//! The finder needs the terms and public address, never a state opening. The ledger supplies the current
//! commitment at settlement.

use super::super::bounty_hunter::Ticket;
use super::super::slot_encrypt::{Hash, Release, SingleUseTicketEnvelope, TicketLease, TicketName, open_single_use_ticket, quorum_of};
use super::*;

const TAG: &[u8] = b"solana-squared.agile.defer/v1";

pub(super) struct Policy {
    vault: Hash,
    members: Vec<Hash>,
    quorum: usize,
    locked: BTreeSet<TicketName>,
    ready: BTreeSet<Digest>,
}

/// Only the authenticated bytes selected for a batch may request releases.
pub struct LockedDeferral<'a> {
    ticket: Ticket<'a>,
    name: TicketName,
    envelope: SingleUseTicketEnvelope,
    policy: Digest,
}

/// The opened offer is immutable until the ledger checks it. It cannot be
/// reconstructed from a plaintext Move.
pub struct OpenedDeferral {
    account: Digest,
    terms: Digest,
    policy: Digest,
    action: Move,
}

impl Statements {
    /// Pin the network and lease signers in the terms. A receiver configured
    /// for plaintext offers has a different digest, even with the same Lean files.
    /// Restore the ticket names already locked by this ledger on restart.
    pub fn sealed_deferrals(mut self, vault: Hash, members: Vec<Hash>, faults: usize, locked: BTreeSet<TicketName>) -> Result<Self, String> {
        let quorum = quorum_of(members.len(), faults).ok_or("invalid lease quorum")?;
        if self.sealed.is_some() || members.len() < 4 || members.iter().collect::<BTreeSet<_>>().len() != members.len() {
            return Err("invalid deferral committee".into());
        }
        self.digest = digest50(TAG, &[&self.digest, &vault, &(quorum as u64).to_le_bytes(), members.as_flattened()]);
        // The same terms pin the one deferral that comes with a single SlbcAdmits shard.
        self.digest = self.escrow_pins()?;
        self.sealed = Some(Policy { vault, members, quorum, locked, ready: BTreeSet::new() });
        Ok(self)
    }

    /// Check the lease before sealing one finder-bound Defer. The ticket keys
    /// come from verify_all_ticket_columns for the indicated slot.
    pub fn seal_deferral(&self, terms: &Terms, account: &Digest, action: &Move, ticket: Ticket<'_>,
        lease: TicketLease, finder: &SigningKey) -> Result<SingleUseTicketEnvelope, String> {
        let p = self.sealed.as_ref().ok_or("no sealed deferral policy")?;
        let name = TicketName { vault: p.vault, epoch: ticket.epoch, slab_id: ticket.slab, ticket_j: ticket.index };
        let Move::Defer { to, .. } = action else { return Err("expected Defer".into()) };
        if terms.statements != self.digest || to.finder != finder.verifying_key().to_bytes() || to.finder != lease.owner
            || !lease.holds(&name, &p.members, p.quorum, &signed_by) || p.locked.contains(&name)
            || ticket.threshold != p.quorum || ticket.keys.len() != p.members.len() || ticket.token.is_some()
        {
            return Err("wrong deferral terms, ticket or finder".into());
        }
        let mut payload = [TAG, &terms.digest(), account].concat();
        action.write(&mut payload);
        let seed = crate::fresh_zk_seed(TAG, [0; 32]).map_err(|e| e.to_string())?;
        let sealed = ticket.seal(&payload, &seed).map_err(|e| format!("seal deferral: {e:?}"))?;
        Ok(sealed.owned_by(p.vault, lease, |word| finder.sign(word).to_bytes()))
    }

    /// Called for a locked batch, before committee releases. The ledger must
    /// persist the returned ticket name before distributing releases. A stale
    /// offer or an invalid proof also consumes its slot.
    pub fn lock_deferral<'a>(&mut self, wire: &[u8], ticket: Ticket<'a>) -> Result<LockedDeferral<'a>, String> {
        let p = self.sealed.as_mut().ok_or("no sealed deferral policy")?;
        let envelope = SingleUseTicketEnvelope::from_bytes(wire).map_err(|_| "expected sealed deferral")?;
        let name = envelope.name(p.vault);
        if (name.epoch, name.slab_id, name.ticket_j) != (ticket.epoch, ticket.slab, ticket.index)
            || ticket.keys.len() != p.members.len() || ticket.threshold != p.quorum
            || ticket.token.is_some() || envelope.blind_token.is_some()
            || !envelope.is_owned(p.vault, &p.members, p.quorum, &signed_by)
        {
            return Err("wrong deferral ticket or owner".into());
        }
        if !p.locked.insert(name) {
            return Err("deferral ticket already locked".into());
        }
        Ok(LockedDeferral { ticket, name, envelope, policy: self.digest })
    }
}

impl LockedDeferral<'_> {
    pub fn name(&self) -> TicketName {
        self.name
    }

    /// Consume the lock. A caller can collect and validate shares before opening.
    pub fn open(self, releases: &[Release]) -> Result<OpenedDeferral, String> {
        let t = self.ticket;
        let (_, bytes) = open_single_use_ticket(t.setup, t.threshold, t.keys, &self.envelope, releases)
            .map_err(|e| format!("open deferral: {e:?}"))?;
        let mut r = bytes.strip_prefix(TAG).ok_or("wrong kind of sealed offer")?;
        let terms = take(&mut r).ok_or("missing terms")?;
        let account = take(&mut r).ok_or("missing account")?;
        let action = Move::from_bytes(r).ok_or("missing offer")?;
        let Move::Defer { to, .. } = &action else { return Err("expected Defer".into()) };
        if self.envelope.owned.as_ref().map(|o| o.lease.owner) != Some(to.finder) {
            return Err("ticket owner is not the finder".into());
        }
        Ok(OpenedDeferral { account, terms, action, policy: self.policy })
    }
}

fn delivery(leg: &AgileLeg, st: &LegStatement) -> Digest {
    digest50(b"solana-squared.agile.delivery/v1", &[&leg.to_bytes(), &st.digest()])
}

impl Policy {
    pub(super) fn consume(&mut self, leg: &AgileLeg, st: &LegStatement) -> bool {
        self.ready.remove(&delivery(leg, st))
    }
}

impl OpenedDeferral {
    pub fn action(&self) -> &Move {
        &self.action
    }

    /// Deliver one exact leg to the ordinary Proof::Agile receiver. The
    /// statement includes the transaction, nonce, slot, roots and deltas.
    /// Only AgileLeg::check can admit the leg and consume the delivery.
    pub fn deliver(self, s: &mut Statements, terms: &Terms, before: &Held, st: &LegStatement) -> Result<AgileLeg, String> {
        if self.policy != s.digest() || self.terms != terms.digest() || self.account != st.key {
            return Err("wrong deferral account or terms".into());
        }
        let leg = AgileLeg { terms: terms.clone(), before: before.clone(), state: None, action: self.action };
        let policy = s.sealed.as_mut().ok_or("no sealed deferral policy")?;
        if !policy.ready.insert(delivery(&leg, st)) {
            return Err("already delivered".into());
        }
        Ok(leg)
    }
}
