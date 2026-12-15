//! A dedicated, non-transferable lease has consecutive call IDs starting
//! at one. Persist only typed request inputs and confirmed outcomes. The
//! controller key and latest pin live outside the buyer's payment journal.
use super::*;
use serde::{Deserialize, Serialize};

type Digest = [u8; 32];
const MAX_BYTES: usize = 1 << 20;

fn invalid() -> InferenceError {
    engine_err("invalid inference controller history")
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Admission {
    model: Digest,
    chain: Digest,
    temperature: u32,
    commit: Digest,
}

impl Admission {
    pub(super) fn capture(client: &InferenceMeter, commit: VrfServerCommitment) -> Self {
        Self {
            model: client.model_plan,
            chain: client.chain().digest(),
            temperature: client.temperature_q16,
            commit: commit.0,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    admission: Admission,
    opened: u64,
    nonce: Digest,
    pin: Digest,
    resolved: Option<(u64, Digest)>,
}

impl Entry {
    fn request(
        &self,
        scope: Digest,
        terms: &Pool5PayWordChannelTerms,
        paid: u32,
    ) -> AsyncPowercallRequest {
        let a = &self.admission;
        step_request(
            scope,
            terms,
            a.model,
            a.chain,
            paid,
            a.temperature,
            VrfServerCommitment(a.commit),
            self.nonce,
            None,
        )
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    authority: Digest,
    initial: u64,
    observed: u64,
    calls: Vec<Entry>,
}

pub struct ControllerHistory {
    scope: Digest,
    terms: Pool5PayWordChannelTerms,
    record: Record,
}

fn authority<A: CallAuthenticator, F: FloorChecker>(
    p: &InferencePolicy<'_, A, F>,
    scope: Digest,
    terms: &Pool5PayWordChannelTerms,
) -> Result<Digest, InferenceError> {
    p.check_policy()?;
    if p.publication.is_some()
        || !p.registry.is_live(p.membrane)
        || p.portal.current_era() >= terms.expiry_slot
        || terms.max_ticks == 0
    {
        return Err(invalid());
    }
    Ok(sha256(&[
        b"DRGCTRL1/authority",
        &scope,
        &terms.app_tag(),
        &p.portal.vk_kernel(),
        &p.lair.lair_id.to_le_bytes(),
        &p.membrane.to_le_bytes(),
        &p.constraint_book,
    ]))
}

fn authenticate(key: &Digest, body: &[u8]) -> blake3::Hash {
    blake3::Hasher::new_keyed(key)
        .update(b"DRGCTRL1/history")
        .update(body)
        .finalize()
}

impl ControllerHistory {
    pub fn new<A: CallAuthenticator, F: FloorChecker>(
        p: &InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
    ) -> Result<Self, InferenceError> {
        let initial = p.portal.current_era();
        if p.lair.soons.get(1).is_some()
            || p.lair.soons.is_settled(1)
            || p.portal.async_powercall(1).is_some()
        {
            return Err(invalid());
        }
        Ok(Self {
            scope,
            terms,
            record: Record {
                authority: authority(p, scope, &terms)?,
                initial,
                observed: initial,
                calls: vec![],
            },
        })
    }

    pub fn len(&self) -> usize {
        self.record.calls.len()
    }
    pub fn is_empty(&self) -> bool {
        self.record.calls.is_empty()
    }

    /// Observe a real admission before dispatch, then the same handle's
    /// confirmed resolution. Exact repeats are safe after lost replies.
    pub fn observe<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        p: &InferencePolicy<'_, A, F>,
        call: &InferenceCall,
    ) -> Result<(), InferenceError> {
        let now = p.portal.current_era();
        let n = self.len();
        let tick = call.tick as usize;
        if authority(p, self.scope, &self.terms)? != self.record.authority
            || now < self.record.observed
            || call.inherited.is_some()
            || tick == 0
            || tick > super::super::handoff::MAX_GENERATION_STEPS
            || call.id() != tick as u64
            || call.id() > self.terms.max_ticks
            || (tick != n && tick != n + 1)
            || p.lair.soons.get(call.id() + 1).is_some()
            || p.portal.async_powercall(call.id() + 1).is_some()
        {
            return Err(invalid());
        }
        let (_, request_pin) =
            p.retained_call(call.id(), call.tick, call.nonce, call.recovery_pin())?;
        let soon = p.lair.soons.get(call.id()).ok_or_else(invalid)?;
        let live = p.portal.async_powercall(call.id()).ok_or_else(invalid)?;
        if soon.header != call.header
            || soon.resolver_lair != p.lair.lair_id
            || request_pin != call.request_port_commit48
            || call.header.open_era > now
        {
            return Err(invalid());
        }
        let previous = self.record.calls.get(tick - 1);
        let admission = call
            .admission
            .as_ref()
            .or_else(|| previous.map(|e| &e.admission))
            .ok_or_else(invalid)?;
        let mut row = Entry {
            admission: admission.clone(),
            opened: call.header.open_era,
            nonce: call.nonce,
            pin: call.recovery_pin(),
            resolved: None,
        };
        if row.request(self.scope, &self.terms, call.tick - 1) != live.request {
            return Err(invalid());
        }
        if let Some(old) = previous {
            row.resolved = old.resolved;
            if &row != old {
                return Err(invalid());
            }
            match &soon.state {
                SoonState::Resolved(value) => {
                    let (_, digest) = p.checkpoint(call)?;
                    let resolution = (value.resolved_at_era, digest);
                    if value.resolved_at_era < row.opened
                        || value.resolved_at_era > now
                        || row.resolved.is_some_and(|r| r != resolution)
                    {
                        return Err(invalid());
                    }
                    row.resolved = Some(resolution);
                }
                SoonState::Narrowing { .. } if row.resolved.is_none() => {}
                _ => return Err(invalid()),
            }
            self.record.calls[tick - 1] = row;
        } else {
            if !matches!(live.status, PowercallStatus::Pending)
                || row.opened < self.record.observed
                || self.record.calls.last().is_some_and(|e| {
                    e.resolved.is_none()
                        || e.admission.model != row.admission.model
                        || e.admission.temperature != row.admission.temperature
                })
            {
                return Err(invalid());
            }
            self.record.calls.push(row);
        }
        self.record.observed = now;
        Ok(())
    }

    /// A pending payment may already have a confirmed callback if the
    /// voucher write was interrupted. The preceding receipt must match too.
    pub fn check_frontier(
        &self,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        last: Option<&InferenceCall>,
        pending: Option<&InferenceCall>,
    ) -> Result<(), InferenceError> {
        let paid = last.map_or(0, |c| c.tick as usize);
        if scope != self.scope
            || terms != self.terms
            || paid + usize::from(pending.is_some()) != self.len()
        {
            return Err(invalid());
        }
        if let Some(call) = last {
            let e = self
                .record
                .calls
                .get(paid.checked_sub(1).ok_or_else(invalid)?)
                .ok_or_else(invalid)?;
            if e.pin != call.recovery_pin() || e.resolved.is_none() || call.inherited.is_some() {
                return Err(invalid());
            }
        }
        if let Some(call) = pending {
            if self.record.calls[paid].pin != call.recovery_pin() || call.inherited.is_some() {
                return Err(invalid());
            }
        }
        Ok(())
    }

    /// Check the payer's authenticated prefix against every admitted
    /// generation step and the offer retained for any pending call.
    pub fn check_job(
        &self,
        plan: Digest,
        prompt: &[u32],
        temp: u32,
        tokens: &[u32],
        pending_offer: Option<VrfServerCommitment>,
    ) -> Result<(), InferenceError> {
        use crate::bonsai_engine::{stapled_prompt_digest_for_tokens, StapledStepChain};
        if tokens.len() + usize::from(pending_offer.is_some()) != self.len() {
            return Err(invalid());
        }
        let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(prompt));
        for (i, e) in self.record.calls.iter().enumerate() {
            let a = &e.admission;
            if a.model != plan || a.temperature != temp || a.chain != chain.digest() {
                return Err(invalid());
            }
            if let Some(&token) = tokens.get(i) {
                if e.resolved.is_none() {
                    return Err(invalid());
                }
                chain.advance(i as u64, token);
            } else if pending_offer.map(|o| o.0) != Some(a.commit) {
                return Err(invalid());
            }
        }
        Ok(())
    }

    pub fn seal(&self, key: &Digest) -> Result<Vec<u8>, InferenceError> {
        if *key == [0; 32] {
            return Err(invalid());
        }
        let mut data = serde_json::to_vec(&self.record).map_err(fault)?;
        if data.len() > MAX_BYTES - 32 {
            return Err(invalid());
        }
        let tag = authenticate(key, &data);
        data.extend_from_slice(tag.as_bytes());
        Ok(data)
    }

    /// Supply the original starting era, a fresh dedicated policy and a
    /// controller-owned pin over the sealed bytes. A valid MAC by itself
    /// cannot distinguish an old prefix. No buyer evidence is replayed.
    pub fn restore<A: CallAuthenticator, F: FloorChecker>(
        p: &mut InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        data: &[u8],
        key: &Digest,
        pin: Digest,
    ) -> Result<Self, InferenceError> {
        if !(33..=MAX_BYTES).contains(&data.len()) || *key == [0; 32] || sha256(&[data]) != pin {
            return Err(invalid());
        }
        let (body, tag) = data.split_at(data.len() - 32);
        if authenticate(key, body) != blake3::Hash::from_bytes(tag.try_into().unwrap()) {
            return Err(invalid());
        }
        let record: Record = serde_json::from_slice(body).map_err(|_| invalid())?;
        let mut history = Self::new(p, scope, terms)?;
        if record.authority != history.record.authority
            || record.initial != history.record.initial
            || record.observed < record.initial
            || record.observed >= terms.expiry_slot
            || record.calls.len() > super::super::handoff::MAX_GENERATION_STEPS
            || record.calls.len() as u64 > terms.max_ticks
        {
            return Err(invalid());
        }
        // Only these two tables change during admission and callbacks.
        let portal = p.portal.clone();
        let soons = p.lair.soons.clone();
        if let Err(e) = history.replay(p, record) {
            *p.portal = portal;
            p.lair.soons = soons;
            return Err(e);
        }
        Ok(history)
    }

    fn replay<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        p: &mut InferencePolicy<'_, A, F>,
        record: Record,
    ) -> Result<(), InferenceError> {
        for e in record.calls {
            let paid = self.len() as u32;
            let req = e.request(self.scope, &self.terms, paid);
            let salt = req.bus_salt;
            advance(p.portal, e.opened, record.observed)?;
            let handle = p.portal.powercall_send_async(req).map_err(fault)?;
            let soon = p
                .lair
                .accept_powercall_async(
                    &handle,
                    p.registry,
                    p.constraint_book,
                    vec![p.membrane],
                    e.opened,
                    handle.expiry_era - 1,
                    salt,
                )
                .map_err(fault)?;
            let call = InferenceCall {
                admission: Some(e.admission),
                publication_pin: None,
                request_port_commit48: handle.request_port_commit48,
                header: soon.header,
                nonce: e.nonce,
                tick: paid + 1,
                inherited: None,
            };
            if e.pin != call.recovery_pin() {
                return Err(invalid());
            }
            self.observe(p, &call)?;
            if let Some((era, digest)) = e.resolved {
                advance(p.portal, era, record.observed)?;
                let ancestor = handle.request_port_commit48;
                let witness = SoonResolutionWitness {
                    causal_ancestor_commit48: Some(ancestor),
                    ..Default::default()
                };
                let port = call
                    .header
                    .commit_port(BusPortDir::Export, call.result_salt(&digest))
                    .map_err(fault)?
                    .0;
                p.portal
                    .fulfill_powercall(call.id(), 0, port.commit, |id, request, _, _| {
                        *request == ancestor
                            && p.lair
                                .soons
                                .resolve_staged(
                                    id,
                                    &call.header,
                                    &[p.membrane],
                                    p.registry,
                                    era,
                                    i128::from(call.tick),
                                    words(digest),
                                    None,
                                    &witness,
                                    |_, _| Ok(port),
                                )
                                .is_ok()
                    })
                    .map_err(fault)?;
                if p.checkpoint(&call)? != (call.tick, digest) {
                    return Err(invalid());
                }
                self.observe(p, &call)?;
            }
        }
        advance(p.portal, record.observed, record.observed)?;
        self.record.observed = record.observed;
        Ok(())
    }
}

fn advance(portal: &mut AnchorPortalHost, era: u64, latest: u64) -> Result<(), InferenceError> {
    if era < portal.current_era() || era > latest {
        return Err(invalid());
    }
    if era > portal.current_era() && !portal.advance_era(era).map_err(fault)?.is_empty() {
        return Err(invalid());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::{fixtures::synth_bonsai_model, BonsaiRunConfig, StapledReplayModel};
    mod observer {
        include!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../dreggference-sdk/tests/support/observer.rs"
        ));
    }

    #[test]
    fn malformed_controller_order_rolls_back_and_allows_exact_retry() {
        let dir = tempfile::tempdir().unwrap();
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let verifier = StapledReplayModel::commit(&model).unwrap();
        let cfg = BonsaiRunConfig {
            chunk_w: 8,
            ..Default::default()
        };
        let scope = [11; 32];
        let key = [13; 32];
        let mut buyer = InferenceMeter::new(
            &verifier,
            &cfg,
            &[3, 4, 5, 6, 7, 8, 9],
            65536,
            scope,
            2,
            3,
            500,
            [43; 32],
            [42; 32],
            &dir.path().join("buyer"),
            &[22; 32],
        )
        .unwrap();
        let terms = *buyer.terms();
        let book = [47; 50];
        let mut lair = observer::observer(400);
        let mut registry = MembraneRegistry::new();
        registry.create_membrane(1, lair.lair_id, book).unwrap();
        let host = || AnchorPortalHost::new([61; 32], 400, 6, false).unwrap();
        let mut portal = host();
        let mut p = InferencePolicy {
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: book,
            publication: None,
        };
        let mut history = ControllerHistory::new(&p, scope, terms).unwrap();
        p.portal.advance_era(401).unwrap();
        let call = p
            .request(&mut buyer, VrfServerCommitment::commit(&[7; 32]))
            .unwrap();
        history.observe(&p, &call).unwrap();
        let valid = history.seal(&key).unwrap();
        let pin = sha256(&[&valid]);
        // Emulate a trusted writer that appended another admission before
        // the first call was resolved. Even its MAC and latest pin agree.
        history.record.calls.push(history.record.calls[0].clone());
        let bad = history.seal(&key).unwrap();
        let mut lair = observer::observer(400);
        let mut portal = host();
        let mut p = InferencePolicy {
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: book,
            publication: None,
        };
        let wheel = p.portal.powercall_wheel_commit();
        for (data, expected) in [(&valid, [0; 32]), (&bad, sha256(&[&bad]))] {
            assert!(
                ControllerHistory::restore(&mut p, scope, terms, data, &key, expected).is_err()
            );
            assert_eq!(p.portal.current_era(), 400);
            assert_eq!(p.portal.powercall_wheel_commit(), wheel);
            assert!(p.portal.async_powercall(1).is_none());
            assert!(p.lair.soons.get(1).is_none());
        }
        let mut restored =
            ControllerHistory::restore(&mut p, scope, terms, &valid, &key, pin).unwrap();
        assert_eq!(p.portal.current_era(), 401);
        let (retained, _) = p
            .retained_call(1, 1, call.nonce(), call.recovery_pin())
            .unwrap();
        restored.observe(&p, &retained).unwrap();
        assert_eq!(restored.seal(&key).unwrap(), valid);
    }
}
