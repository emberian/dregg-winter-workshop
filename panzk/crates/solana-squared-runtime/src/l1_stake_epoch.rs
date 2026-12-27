// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proposed admission for one epoch. The outgoing committee must certify
//! the resulting entry. An individual node's list of replies has no authority
//! to change the denominator of the epoch in which it hears them.
use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::Handoff;
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::flow_curve::FlowKeyDeal;
use panzk_zkvm::solana_squared::flow_handover::ceremony::{MAX_SEATS, Member, Operator, Plan, Public};
use panzk_zkvm::solana_squared::operator::{Step, signed_by, voting_stakes};
use panzk_zkvm::solana_squared::slot_encrypt::opens;

use crate::l1::{L1Rpc, VaultClient};
use crate::slots::Seating;
use crate::terms::{next_entry_of_staked, step_of_staked};

type Key = [u8; 32];

/// How many of the `n` members open a sum of orders, each with one share: more than two thirds of them, or, where they vote for `stakes`, as many as every quorum of the stake has. `None`: with
/// these stakes no number of equal shares opens for every quorum and for no third.
pub(crate) fn threshold(n: usize, stakes: &[u64]) -> Option<usize> {
    if stakes.is_empty() { Some(FlowKeyDeal::default_supermajority_threshold(n)) } else { opens(n, 0, stakes) }
}

/// Derive a sound Flow `Seating` (`1..=MAX_SEATS` virtual seats) for `n` operators with optional
/// unequal stakes: unit seats when `threshold(n, stakes)` exists, or `Seating::by_stake` (up to
/// [`MAX_SEATS`]) so every `> 2/3` stake quorum opens and no `<= 1/3` stake coalition opens.
pub(crate) fn seating_for(n: usize, stakes: &[u64]) -> Option<Seating> {
    if !(1..=MAX_SEATS).contains(&n) {
        return None;
    }
    if let Some(t) = threshold(n, stakes) {
        return Some(Seating {
            seats: vec![1; n],
            threshold: t as u32,
        });
    }
    if stakes.len() != n {
        return None;
    }
    let total = stakes.iter().try_fold(0u64, |acc, s| acc.checked_add(*s))?;
    for cap in (n as u32).max(16)..=(MAX_SEATS as u32) {
        if let Some(s) = Seating::by_stake(cap, stakes) {
            let sum = s.seats.iter().try_fold(0usize, |acc, &k| acc.checked_add(k as usize))?;
            if (1..=MAX_SEATS).contains(&sum)
                && u64::from(s.threshold) * 2 > sum as u64
                && s.opens(stakes, total)
                && s.shut(stakes, total)
            {
                return Some(s);
            }
        }
    }
    None
}

/// A vote for admission into the epoch after a particular predecessor.
/// A Flow registration alone is reusable across epochs. Bind it to this
/// vault, closing batch, and the draw key and amount that are actually bonded.
#[derive(Clone)]
pub struct Reply {
    pub voter: Key,
    pub registration: Vec<u8>,
    pub signature: [u8; 64],
}

impl Reply {
    fn message(&self, previous: &Handoff, closing: &Key, stake: u64, draw: &[u64; 4]) -> Vec<u8> {
        let mut msg = b"SSQSTAKE-REPLY-1".to_vec();
        msg.extend(previous.to_bytes());
        msg.extend(closing);
        msg.extend(self.voter);
        msg.extend(stake.to_le_bytes());
        msg.extend(dsig_solana_wire::ledger_run::bytes(draw));
        msg.extend(&self.registration);
        msg
    }

    pub fn sign(key: &SigningKey, operator: &Operator, previous: &Handoff, closing: &Key, stake: u64) -> Self {
        let mut r = Self { voter: key.verifying_key().to_bytes(), registration: operator.registration(), signature: [0; 64] };
        let msg = r.message(previous, closing, stake, &crate::core::vrf_secret(key).public().0);
        r.signature = key.sign(&msg).to_bytes();
        r
    }
}

/// Candidate table derived from one read of stake.so. The signing order,
/// virtual seats for private orders, and root shown to light clients all
/// follow the same ordered keys. A proposal is never a certificate.
pub struct Proposal {
    previous: Handoff,
    entry: Handoff,
    keys: Vec<Key>,
    stakes: Vec<u64>,
    recipients: Vec<Member>,
}

impl<R: L1Rpc> VaultClient<R> {
    /// Validate a proposed list of responders against one consistent scan
    /// of the pool. An absent bond, a stale response, or two registrations
    /// under a single voting key invalidate the proposal.
    pub fn stake_proposal(&self, previous: &Handoff, closing: Key, replies: &[Reply]) -> Result<Proposal, String> {
        if previous.instance != self.vault_address || !previous.numbers_sound() || previous.epoch == u64::MAX {
            return Err("invalid predecessor for this vault".into());
        }
        if replies.is_empty() || replies.len() > dsig_solana_wire::bridge_vault::MAX_MEMBERS {
            return Err("no responders or too many responders".into());
        }
        let snapshot = self.observe_clean()?;
        if snapshot.frozen {
            return Err("cannot hand over a frozen vault".into());
        }
        let bonds: BTreeMap<_, _> = snapshot.stakers.iter().map(|s| (s.key, s)).collect();
        let mut admitted = BTreeMap::new();
        for r in replies {
            let stake = bonds.get(&r.voter).filter(|s| s.bonded > 0).ok_or("responder has no active bond")?;
            let member = Member::verify(r.voter, &r.registration).map_err(|_| "invalid Flow registration")?;
            if !signed_by(&r.voter, &r.message(previous, &closing, stake.bonded, &stake.vrf), &r.signature) {
                return Err("invalid stake reply for this epoch or bond".into());
            }
            if admitted.insert(r.voter, member).is_some() {
                return Err("a voter answered twice".into());
            }
        }
        let keys: Vec<_> = admitted.keys().copied().collect();
        let (stakes, _) = voting_stakes(&keys, snapshot.stakers.iter().map(|s| (s.key, s.bonded)))
            .ok_or("duplicate or overflowing voter weights")?;
        let faults = (keys.len() as u32 - 1) / 3;
        let entry = next_entry_of_staked(previous, closing, &keys, &stakes, faults)?;
        Ok(Proposal { previous: *previous, entry, keys, stakes, recipients: admitted.into_values().collect() })
    }
}

impl Proposal {
    pub fn entry(&self) -> &Handoff { &self.entry }
    pub fn voters(&self) -> &[Key] { &self.keys }
    pub fn weights(&self) -> &[u64] { &self.stakes }

    /// A first deal or a reshare from the previous Flow window. Return
    /// each virtual seat's owner so a weighted operator gets all its shares.
    pub fn deal<'a>(&self, first: u64, slots: u32, previous: Option<(&'a Public, Vec<u16>)>) -> Result<(Plan<'a>, Vec<usize>), String> {
        let seating = seating_for(self.keys.len(), &self.stakes)
            .ok_or("no safe Flow seating for this stake distribution")?;
        let owners = seating.seats.iter().enumerate().flat_map(|(i, n)| std::iter::repeat_n(i, *n as usize)).collect();
        let plan = Plan::new_seated(self.entry.instance, self.entry.digest(&HostKeccak256), first, slots,
            seating.threshold as usize, &seating.seats, self.recipients.clone(), previous)
            .map_err(|error| format!("Flow handover: {error:?}"))?;
        Ok((plan, owners))
    }

    /// The signatures are those of the outgoing voters over the entire
    /// next entry. The incoming votes have no weight in this decision.
    pub fn certify(&self, leaving: &[Key], stakes: &[u64], signatures: impl IntoIterator<Item = (u32, [u8; 64])>) -> Result<Step, String> {
        step_of_staked(&self.previous, &self.entry, leaving, stakes, signatures)
    }
}
