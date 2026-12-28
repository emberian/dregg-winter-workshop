// SPDX-License-Identifier: AGPL-3.0-or-later
//! Slot registration gossip. Repeated small announcements, one pull per
//! missing file. Both proving and admission (including hashing the column
//! tree) use the existing key worker, never the consensus thread.

use super::{BroadcastTarget, Common, Effects, KeyJob, MadeKeys, NodeEffect, PeerId, SlotKeys, WireMsg, send, to_all};
use crate::slots::windows::{Job, Offer, Plan, WIDTH, Windows, window};
use crate::wire::PayloadBytes;
use ed25519_dalek::SigningKey;

impl Common {
    pub(super) fn slot_keys(&self, pair: u32) -> Option<&SlotKeys> {
        let first = self.slots.as_deref()?;
        match window(pair) {
            0 => Some(first),
            id => self.windows.active.get(&id).map(|w| &w.keys),
        }
    }

    pub(super) fn next_window(&self) -> u32 {
        self.seats.1.slot_windows.last().map_or(1, |p| p.id.saturating_add(1))
    }

    pub(super) fn check_window(&self, plan: &Plan, pair: u32) -> Result<(), String> {
        let first = self.slots.as_ref().ok_or("no slot keys")?;
        if plan.id != self.next_window() || !plan.due(pair) {
            return Err("slot window out of turn".into());
        }
        if !plan.valid(first) || !self.windows.has(plan) {
            return Err("slot window missing a quorum of verified files".into());
        }
        Ok(())
    }

    fn wants_registration(&self, id: u32, seat: u32) -> bool {
        self.slots.as_ref().is_some_and(|s| id > 0 && id <= window(u32::MAX) && (seat as usize) < s.seating.seats.iter().sum::<u32>() as usize)
            && !self.windows.working.contains(&(id, seat)) && !self.windows.active.contains_key(&id)
            && (id == self.next_window() || self.seats.1.slot_windows.iter().any(|p| p.id == id && p.files.get(seat as usize).is_some_and(|f| !f.is_empty())))
    }

    fn wants_offer(&self, offer: &Offer) -> bool {
        let at = (offer.id, offer.seat);
        self.wants_registration(at.0, at.1) && match self.seats.1.slot_windows.iter().find(|p| p.id == at.0) {
            None => !self.windows.offers.contains_key(&at),
            Some(p) => p.files[at.1 as usize] == offer.member.blake3_hex
                && self.windows.offers.get(&at).is_none_or(|s| s.member != offer.member),
        }
    }

    pub(super) fn offered(&mut self, from: PeerId, offer: Offer) -> Result<Effects, String> {
        if !self.wants_offer(&offer) { return Ok(vec![]); }
        offer.check(self.slots.as_ref().unwrap(), &self.roster)?;
        let at = (offer.id, offer.seat);
        if self.windows.asked.get(&at).is_some_and(|ms| self.now_ms.saturating_sub(*ms) < 4 * self.retry_ms()) {
            return Ok(vec![]);
        }
        self.windows.asked.insert(at, self.now_ms);
        Ok(vec![send(from, WireMsg::FetchSlotRegistration { id: at.0, seat: at.1 })])
    }

    pub(super) fn show_registration(&self, to: PeerId, id: u32, seat: u32) -> Effects {
        if self.slots.is_none() || !self.windows.offers.contains_key(&(id, seat)) { return vec![]; }
        Windows::load(&self.dir, id, seat).map(|(offer, file)| send(to, WireMsg::SlotRegistrationFile { offer, file })).into_iter().collect()
    }

    pub(super) fn window_job(&mut self, job: Job) -> NodeEffect {
        self.windows.working.insert(job.at);
        NodeEffect::MakeKeys(Box::new(KeyJob {
            roster: self.com.roster, index: job.at.1, secret: Default::default(), numbers: 0..0,
            rounds: 0, bits: 0, seals: false, slab: None, window: Some(job), forced: None,
        }))
    }

    pub(super) fn check_registration(&mut self, offer: Offer, file: PayloadBytes) -> Result<Effects, String> {
        if !self.wants_offer(&offer) { return Ok(vec![]); }
        let first = self.slots.as_ref().unwrap().clone();
        offer.check(&first, &self.roster)?;
        if file.as_slice().len() > 16 << 20 || blake3::hash(file.as_slice()).to_hex().as_str() != offer.member.blake3_hex {
            return Err("not the signed slot file".into());
        }
        Ok(vec![self.window_job(Job { first, at: (offer.id, offer.seat), received: Some((offer, file)), seed: None })])
    }

    pub(super) fn checked_window(&mut self, keys: MadeKeys, signer: Option<&SigningKey>) -> Result<Effects, String> {
        let Some((at, made)) = keys.window else { return Ok(vec![]) };
        self.windows.working.remove(&at);
        if !self.wants_registration(at.0, at.1) { return Ok(vec![]); }
        let Some(result) = made.lock().map_err(|_| "slot key worker")?.take() else { return Ok(vec![]) };
        let checked = result?;
        if self.wants_offer(&checked.offer) {
            self.windows.save(&self.dir, self.slots.as_ref().unwrap(), checked, signer)?;
            self.windows.told = 0;
        }
        Ok(vec![])
    }

    /// Recover the agreed set from a checkpoint. Check local files again,
    /// and fetch missing ones from the holder or any maker that kept them.
    pub(super) fn keep_windows(&mut self) -> Result<Effects, String> {
        let Some(first) = self.slots.clone() else { return Ok(vec![]) };
        let plans = self.seats.1.slot_windows.clone();
        let Some(oldest) = plans.first() else { return Ok(vec![]) };
        self.windows.retain(&self.dir, oldest.id);
        let mut out = vec![];
        for plan in plans.iter().rev() {
            if self.windows.active.contains_key(&plan.id) { continue; }
            if !plan.valid(&first) { return Err("invalid slot window in state".into()); }
            for (i, hash) in plan.files.iter().enumerate() {
                let at = (plan.id, i as u32);
                if hash.is_empty() || self.windows.working.contains(&at) || self.windows.offers.get(&at).is_some_and(|o| &o.member.blake3_hex == hash)
                    || self.windows.asked.get(&at).is_some_and(|ms| self.now_ms.saturating_sub(*ms) < 8 * self.retry_ms()) { continue; }
                self.windows.asked.insert(at, self.now_ms);
                if let Some((o, f)) = Windows::load(&self.dir, at.0, at.1)
                    && let Ok(effects) = self.check_registration(o, f)
                    && !effects.is_empty() {
                    out.extend(effects);
                    continue;
                }
                let ask = WireMsg::FetchSlotRegistration { id: at.0, seat: at.1 };
                if let Some(m) = first.seating.holder(at.1) { out.push(send(PeerId::Committee(m), ask.clone())); }
                out.push(send(self.maker(self.now_ms / self.retry_ms().max(1)), ask));
            }
            self.windows.activate(&first, plan, &self.roster, self.manifest.stakes())?;
        }
        if let Some(rules) = &mut self.com.slots {
            rules.pairs = self.windows.active.keys().next_back().map_or(WIDTH, |id| (id + 1).saturating_mul(WIDTH));
        }
        Ok(out)
    }

    pub(super) fn announce(&self, msg: WireMsg) -> Effects {
        let makers = if self.chain.is_some() { to_all(BroadcastTarget::AllProducers, msg.clone()) } else { send(PeerId::Sequencer, msg.clone()) };
        vec![makers, to_all(BroadcastTarget::AllCommittee, msg)]
    }
}
