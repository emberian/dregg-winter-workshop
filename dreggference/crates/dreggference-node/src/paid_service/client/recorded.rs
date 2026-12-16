//! One authenticated envelope binds the controller and the payer position.
//! The independent latest pin, not the envelope itself, supplies freshness.
use super::{
    check_model, CallAuthenticator, ClientFrontier, FloorChecker, InferencePolicy, LiveLease,
    PaidClient, StapledReplayModel, TabTickFrame, Word,
};
use crate::bonsai_engine::meter::{ControllerHistory, VrfServerCommitment};
use dreggference_wire::receipt::sha256;
use std::path::Path;

const MAX_PAIR: usize = (2 << 20) - 32;

fn tag(custody: &Word, body: &[u8]) -> blake3::Hash {
    blake3::Hasher::new_keyed(custody)
        .update(b"paid/controller-pair/v1")
        .update(body)
        .finalize()
}

fn pack(custody: &Word, frontier: &[u8], controller: &[u8]) -> Result<(Vec<u8>, Word), String> {
    if *custody == [0; 32]
        || !(33..=4096).contains(&frontier.len())
        || controller.is_empty()
        || controller.len() > MAX_PAIR - 36 - frontier.len()
    {
        return Err("invalid controller checkpoint".into());
    }
    let mut bytes = Vec::with_capacity(36 + frontier.len() + controller.len());
    bytes.extend_from_slice(&(frontier.len() as u32).to_le_bytes());
    bytes.extend_from_slice(frontier);
    bytes.extend_from_slice(controller);
    let mac = tag(custody, &bytes);
    bytes.extend_from_slice(mac.as_bytes());
    let pin = sha256(&[&bytes]);
    Ok((bytes, pin))
}

fn unpack<'a>(custody: &Word, bytes: &'a [u8], pin: Word) -> Result<(&'a [u8], &'a [u8]), String> {
    if *custody == [0; 32] || !(70..=MAX_PAIR).contains(&bytes.len()) || sha256(&[bytes]) != pin {
        return Err("missing or stale controller checkpoint".into());
    }
    let (body, mac) = bytes.split_at(bytes.len() - 32);
    if tag(custody, body) != blake3::Hash::from_bytes(mac.try_into().unwrap()) {
        return Err("unauthenticated controller checkpoint".into());
    }
    let size = u32::from_le_bytes(body[..4].try_into().unwrap()) as usize;
    if !(33..=4096).contains(&size) || size >= body.len() - 4 {
        return Err("malformed controller checkpoint".into());
    }
    Ok(body[4..].split_at(size))
}

impl ClientFrontier {
    fn matches_history(&self, history: &ControllerHistory) -> Result<(), String> {
        history
            .check_frontier(
                self.scope,
                self.terms,
                self.last.as_deref(),
                self.pending.as_ref().map(|p| p.call.as_ref()),
            )
            .map_err(|e| e.to_string())
    }

    fn pair(&self, history: &ControllerHistory, custody: &Word) -> Result<(Vec<u8>, Word), String> {
        self.matches_history(history)?;
        let (frontier, _) = self.seal(custody)?;
        let controller = history.seal(custody).map_err(|e| e.to_string())?;
        pack(custody, &frontier, &controller)
    }
}

impl<'a> PaidClient<'a> {
    fn check_custody(&self, custody: &Word) -> Result<(), String> {
        if !self.meter.matches_custody(custody) {
            return Err("checkpoint custody differs from payer".into());
        }
        Ok(())
    }

    pub fn pending_offer(&self) -> Option<VrfServerCommitment> {
        self.pending.as_ref().map(|p| p.offer)
    }

    /// Save at binding, immediately after request admission (before sending
    /// the challenge) and after acknowledgement. Retain the pin separately.
    pub fn checkpoint<A: CallAuthenticator, F: FloorChecker>(
        &self,
        policy: &InferencePolicy<'_, A, F>,
        history: &mut ControllerHistory,
        custody: &Word,
    ) -> Result<(Vec<u8>, Word), String> {
        self.check_custody(custody)?;
        self.check_policy(policy)?;
        let frontier = self.frontier()?;
        if let Some(call) = self
            .pending
            .as_ref()
            .map(|p| &p.call)
            .or(self.last.as_ref())
        {
            history.observe(policy, call).map_err(|e| e.to_string())?;
        }
        frontier.pair(history, custody)
    }

    /// Admit a request without exposing its challenge until two writes
    /// succeed. The authenticated controller snapshot is the write-ahead
    /// record. The callback must durably publish the returned pin before
    /// reporting success. On any uncertain write, discard the session and
    /// reopen using the latest independently trusted pin.
    pub fn request_recorded<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        offer: VrfServerCommitment,
        history: &mut ControllerHistory,
        custody: &Word,
        save: impl FnOnce(Vec<u8>, Word) -> Result<(), String>,
    ) -> Result<Word, String> {
        self.check_custody(custody)?;
        self.frontier()?.matches_history(history)?;
        let retry = self.pending.is_some();
        let nonce = self.request_inner(policy, offer, true)?;
        if retry {
            // The matching challenge is already durable. Never issue a
            // replacement or create a second callback.
            return Ok(nonce);
        }
        let record = self.checkpoint(policy, history, custody);
        self.failed = true;
        let committed = record
            .and_then(|(body, pin)| save(body, pin))
            .and_then(|()| {
                self.meter
                    .commit_admission(offer, nonce)
                    .map_err(|e| e.to_string())
            });
        if let Err(err) = committed {
            self.pending = None;
            self.publish(None);
            return Err(err);
        }
        self.failed = false;
        self.publish(Some(policy.portal.current_era()));
        Ok(nonce)
    }

    /// Commit the resolved callback while the durable client still points
    /// to its original challenge. No frame is released on storage failure.
    pub fn fulfill_recorded<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        response: Vec<u8>,
        history: &mut ControllerHistory,
        custody: &Word,
        save: impl FnOnce(Vec<u8>, Word) -> Result<(), String>,
    ) -> Result<(u32, TabTickFrame), String> {
        self.check_custody(custody)?;
        let frontier = self.frontier()?;
        frontier.matches_history(history)?;
        self.fulfill_after_snapshot(policy, response, |policy, call| {
            history.observe(policy, call).map_err(|e| e.to_string())?;
            let (bytes, pin) = frontier.pair(history, custody)?;
            save(bytes, pin)
        })
    }

    /// The supplied controller must start at the original genesis era.
    /// The freshly admitted lease gives the observation floor after replay.
    #[allow(clippy::too_many_arguments)]
    pub fn resume_recorded<A: CallAuthenticator, F: FloorChecker>(
        model: &'a super::super::PaidVerifier<'a>,
        prompt: &[u32],
        temp: u32,
        lease: &LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &mut InferencePolicy<'_, A, F>,
        bytes: &[u8],
        pin: Word,
    ) -> Result<(Self, ControllerHistory), String> {
        check_model(&model.0)?;
        Self::resume_recorded_inner(
            &model.0, prompt, temp, lease, outbox, custody, policy, bytes, pin,
        )
    }

    /// Verify a completed result without repairing admission, publishing
    /// a live heartbeat or handing out a payment-capable client.
    #[allow(clippy::too_many_arguments)]
    pub fn recover_recorded_tokens<A: CallAuthenticator, F: FloorChecker>(
        model: &'a super::super::PaidVerifier<'a>,
        prompt: &[u32],
        temp: u32,
        lease: &LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &mut InferencePolicy<'_, A, F>,
        bytes: &[u8],
        pin: Word,
        steps: u32,
    ) -> Result<Vec<u32>, String> {
        check_model(&model.0)?;
        let (client, _) = Self::replay_recorded_inner(
            &model.0,
            prompt,
            temp,
            lease,
            outbox,
            custody,
            policy,
            bytes,
            pin,
            Some(steps),
        )?;
        Ok(client.tokens().to_vec())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resume_recorded_inner<A: CallAuthenticator, F: FloorChecker>(
        model: &'a StapledReplayModel<'a>,
        prompt: &[u32],
        temp: u32,
        lease: &LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &mut InferencePolicy<'_, A, F>,
        bytes: &[u8],
        pin: Word,
    ) -> Result<(Self, ControllerHistory), String> {
        let (mut client, history) = Self::replay_recorded_inner(
            model, prompt, temp, lease, outbox, custody, policy, bytes, pin, None,
        )?;
        client.start_resumed(outbox, lease, policy.portal.current_era());
        Ok((client, history))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn replay_recorded_inner<A: CallAuthenticator, F: FloorChecker>(
        model: &'a StapledReplayModel<'a>,
        prompt: &[u32],
        temp: u32,
        lease: &LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &mut InferencePolicy<'_, A, F>,
        bytes: &[u8],
        pin: Word,
        completed_steps: Option<u32>,
    ) -> Result<(Self, ControllerHistory), String> {
        let (frontier, controller) = unpack(custody, bytes, pin)?;
        // A valid controller envelope may still have the wrong local payer
        // journal. Leave the caller's fresh controller untouched on refusal.
        let portal = policy.portal.clone();
        let soons = policy.lair.soons.clone();
        let result = (|| {
            let history = ControllerHistory::restore(
                policy,
                lease.scope,
                lease.terms,
                controller,
                custody,
                sha256(&[controller]),
            )
            .map_err(|e| e.to_string())?;
            if policy.portal.current_era() > lease.observed_slot {
                return Err("funding observation predates controller checkpoint".into());
            }
            // Replay first at the original era, then advance to the
            // independently observed bank. No restored request may expire
            // during that hop. All Soonvars share this live lease and the
            // registry was checked by replay, so no eviction pass is needed.
            if policy.portal.current_era() < lease.observed_slot
                && !policy
                    .portal
                    .advance_era(lease.observed_slot)
                    .map_err(|e| format!("advance restored portal: {e:?}"))?
                    .is_empty()
            {
                return Err("controller request expired during recovery".into());
            }
            let frontier =
                ClientFrontier::restore(frontier, sha256(&[frontier]), custody, lease, policy)?;
            frontier.matches_history(&history)?;
            if completed_steps.is_some_and(|steps| {
                steps == 0 || frontier.pending.is_some() || frontier.acknowledged != steps
            }) {
                return Err("purchase has no completely acknowledged result".into());
            }
            let mut client = Self::resume_inner(
                model, prompt, temp, lease, outbox, custody, policy, frontier, true,
            )?;
            // A completed payment write can promote the pending handle to
            // last during resume_inner. Validate that new frontier too.
            client.frontier()?.matches_history(&history)?;
            history
                .check_job(
                    client.plan_digest(),
                    prompt,
                    temp,
                    client.tokens(),
                    client.pending_offer(),
                )
                .map_err(|e| e.to_string())?;
            // Only after every independent check succeeds may the pinned
            // transition replace the previous buyer checkpoint.
            if let Some(steps) = completed_steps {
                if client.awaiting_ack() || client.tokens().len() != steps as usize {
                    return Err("purchase has no completely acknowledged result".into());
                }
            } else if let Some(pending) = &client.pending {
                client
                    .meter
                    .restore_admission(pending.offer, pending.call.nonce())
                    .map_err(|e| e.to_string())?;
            }
            Ok((client, history))
        })();
        if result.is_err() || completed_steps.is_some() {
            *policy.portal = portal;
            policy.lair.soons = soons;
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sealed_pair_refuses_swaps_truncation_and_rollback() {
        let key = [5; 32];
        let frontier = [31; 61];
        let controller = [13; 64];
        let (bytes, pin) = pack(&key, &frontier, &controller).unwrap();
        assert_eq!(
            unpack(&key, &bytes, pin).unwrap(),
            (frontier.as_slice(), controller.as_slice())
        );
        let (later, latest) = pack(&key, &[32; 61], &[14; 64]).unwrap();
        assert!(unpack(&key, &bytes, latest).is_err());
        assert!(unpack(&[6; 32], &bytes, pin).is_err());
        let mut swapped = bytes.clone();
        swapped[4..4 + frontier.len()].copy_from_slice(&later[4..4 + frontier.len()]);
        assert!(unpack(&key, &swapped, sha256(&[&swapped])).is_err());
        for n in 0..bytes.len() {
            let cut = &bytes[..n];
            assert!(unpack(&key, cut, sha256(&[cut])).is_err());
        }
    }
}
