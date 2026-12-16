//! A dedicated generation has consecutive call IDs starting at one. A
//! published transfer starts a new payment cursor without resetting call
//! IDs or the model chain. Persist typed request inputs and outcomes. The
//! controller key and latest pin live outside the buyer's payment journal.
use super::super::{handoff::MAX_GENERATION_STEPS, GenerationHandoff, PortalHandoff};
use super::*;
use crate::bonsai_engine::StapledStepChain;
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
    prompt: Digest,
    chain: Digest,
    temperature: u32,
    commit: Digest,
}

impl Admission {
    pub(super) fn capture(client: &InferenceMeter, commit: VrfServerCommitment) -> Self {
        Self {
            model: client.model_plan,
            prompt: client.chain().prompt_digest(),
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
        inherited: Option<Digest>,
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
            inherited,
        )
    }
}

// donor_calls includes a final unresolved competing request, if present.
// paid counts only selected responses. The distinction is required for
// the restored portal to allocate exactly the same successor call IDs.
#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Transfer {
    donor_calls: usize,
    paid: usize,
    era: u64,
    grant: Digest,
    chain: Digest,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    authority: Digest,
    initial: u64,
    observed: u64,
    calls: Vec<Entry>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    transfer: Option<Transfer>,
}

#[derive(Clone, Copy)]
enum Order<'a> {
    Direct,
    Transferred(&'a GenerationHandoff),
    Published(&'a GenerationHandoff, u64),
}

pub struct ControllerHistory {
    scope: Digest,
    terms: Pool5PayWordChannelTerms,
    successor: Option<Pool5PayWordChannelTerms>,
    record: Record,
}

fn authority<A: CallAuthenticator, F: FloorChecker>(
    p: &InferencePolicy<'_, A, F>,
    scope: Digest,
    terms: &Pool5PayWordChannelTerms,
    successor: Option<&Pool5PayWordChannelTerms>,
) -> Result<Digest, InferenceError> {
    p.check_policy()?;
    if p.publication.is_some() != successor.is_some()
        || !p.registry.is_live(p.membrane)
        || p.portal.current_era() >= successor.unwrap_or(terms).expiry_slot
        || terms.max_ticks == 0
    {
        return Err(invalid());
    }
    let base = sha256(&[
        b"DRGCTRL1/authority",
        &scope,
        &terms.app_tag(),
        &p.portal.vk_kernel(),
        &p.lair.lair_id.to_le_bytes(),
        &p.membrane.to_le_bytes(),
        &p.constraint_book,
    ]);
    if let Some(to) = successor {
        if to.max_ticks == 0
            || to.payer_refund_owner_root != terms.payer_refund_owner_root
            || to.payee_owner_root == terms.payee_owner_root
            || to.pay_root == terms.pay_root
        {
            return Err(invalid());
        }
        Ok(sha256(&[
            b"DRGCTRL1/network",
            &base,
            &to.app_tag(),
            &p.publication_pin().ok_or_else(invalid)?,
        ]))
    } else {
        Ok(base)
    }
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
        Self::start(p, scope, terms, None)
    }

    /// A single generation with a donor and one funded successor. Both
    /// controllers must use the same durable publication directory.
    pub fn new_network<A: CallAuthenticator, F: FloorChecker>(
        p: &InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: [Pool5PayWordChannelTerms; 2],
    ) -> Result<Self, InferenceError> {
        Self::start(p, scope, terms[0], Some(terms[1]))
    }

    fn start<A: CallAuthenticator, F: FloorChecker>(
        p: &InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        successor: Option<Pool5PayWordChannelTerms>,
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
            successor,
            record: Record {
                transfer: None,
                authority: authority(p, scope, &terms, successor.as_ref())?,
                initial,
                observed: initial,
                calls: vec![],
            },
        })
    }

    /// Total admitted calls, including the losing donor challenge if any.
    /// Paid steps follow the generation chain independently of this count.
    pub fn len(&self) -> usize {
        self.record.calls.len()
    }
    pub fn is_empty(&self) -> bool {
        self.record.calls.is_empty()
    }

    // Translate a global zero-based admission to the lease-local paid
    // cursor and authenticated parent grant. Never trust a serialized ID.
    fn position(
        &self,
        idx: usize,
    ) -> Result<(Pool5PayWordChannelTerms, u32, Option<Digest>), InferenceError> {
        if let Some(t) = self.record.transfer {
            if idx >= t.donor_calls {
                let local = idx - t.donor_calls;
                if local >= MAX_GENERATION_STEPS - t.paid {
                    return Err(invalid());
                }
                return Ok((
                    self.successor.ok_or_else(invalid)?,
                    local as u32,
                    Some(t.grant),
                ));
            }
        }
        if idx >= MAX_GENERATION_STEPS {
            return Err(invalid());
        }
        Ok((self.terms, idx as u32, None))
    }

    /// Recover a handle by its original Powercall ID. A losing admission
    /// still occupies its original slot and remains unresolved.
    pub fn call<A: CallAuthenticator, F: FloorChecker>(
        &self,
        p: &InferencePolicy<'_, A, F>,
        id: u64,
    ) -> Result<InferenceCall, InferenceError> {
        self.handle(
            p,
            id,
            self.record
                .transfer
                .is_some_and(|cut| id <= cut.paid as u64),
        )
    }

    fn handle<A: CallAuthenticator, F: FloorChecker>(
        &self,
        p: &InferencePolicy<'_, A, F>,
        id: u64,
        paid_donor: bool,
    ) -> Result<InferenceCall, InferenceError> {
        let idx = usize::try_from(id)
            .ok()
            .and_then(|i| i.checked_sub(1))
            .ok_or_else(invalid)?;
        let e = self.record.calls.get(idx).ok_or_else(invalid)?;
        let (terms, paid, inherited) = self.position(idx)?;
        if authority(p, self.scope, &self.terms, self.successor.as_ref())? != self.record.authority
            || p.portal.current_era() < self.record.observed
        {
            return Err(invalid());
        }
        let (mut call, _) = p.retained_handle(id, paid + 1, e.nonce, e.pin, paid_donor)?;
        let live = p.portal.async_powercall(id).ok_or_else(invalid)?;
        if live.request != e.request(self.scope, &terms, paid, inherited) {
            return Err(invalid());
        }
        call.admission = Some(e.admission.clone());
        call.inherited = inherited;
        match e.resolved {
            None if live.status == PowercallStatus::Pending => {}
            Some((era, digest))
                if p.checkpoint(&call)? == (paid + 1, digest)
                    && matches!(&p.lair.soons.get(id).ok_or_else(invalid)?.state,SoonState::Resolved(value) if value.resolved_at_era==era) =>
                {}
            _ => return Err(invalid()),
        }
        Ok(call)
    }

    /// Record the already published grant. No choice is made or repaired
    /// here. Both the exact donor boundary and the lease index must exist.
    pub fn transfer<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        p: &InferencePolicy<'_, A, F>,
        packet: &GenerationHandoff,
    ) -> Result<(), InferenceError> {
        let successor = self.successor.ok_or_else(invalid)?;
        let directory = p.publication.ok_or_else(invalid)?;
        let paid = packet.tokens().len();
        let grant = packet.digest();
        let now = p.portal.current_era();
        let n = self.len();
        if paid == 0
            || paid >= MAX_GENERATION_STEPS
            || !(paid..=paid + 1).contains(&n)
            || !packet.targets(&successor, self.scope)
            || self.record.transfer.is_some()
            || p.portal.async_powercall(n as u64 + 1).is_some()
        {
            return Err(invalid());
        }
        let a = &self.record.calls[0].admission;
        if !packet.matches_job(a.model, a.prompt, a.temperature) {
            return Err(invalid());
        }
        let mut chain = StapledStepChain::new(a.prompt);
        let lease = handoff_predecessor(self.scope, &self.terms);
        let mut digest = [0; 32];
        for (idx, &token) in packet.tokens().iter().enumerate() {
            let e = &self.record.calls[idx];
            let next = e.resolved.ok_or_else(invalid)?.1;
            if e.admission.chain != chain.digest() {
                return Err(invalid());
            }
            PortalHandoff::new(p.portal, directory)
                .confirm_step(lease, idx as u32, digest, next)?;
            digest = next;
            chain.advance(idx as u64, token);
        }
        if n > paid {
            let rival = &self.record.calls[paid];
            if now < self.terms.expiry_slot {
                self.call(p, n as u64)?;
            } else {
                // A late donor challenge may have timed out before we
                // observed the grant. It cannot become a retained handle.
                let live = p.portal.async_powercall(n as u64).ok_or_else(invalid)?;
                if live.request != rival.request(self.scope, &self.terms, paid as u32, None)
                    || !matches!(live.status,PowercallStatus::TimedOutRefunded{refunded_era} if refunded_era >= self.terms.expiry_slot && refunded_era <= now)
                {
                    return Err(invalid());
                }
            }
            if rival.resolved.is_some() || rival.admission.chain != chain.digest() {
                return Err(invalid());
            }
        }
        let last = self.handle(p, paid as u64, true)?;
        if !packet.matches_source(
            self.scope,
            &self.terms,
            paid as u32,
            digest,
            &last.request_port_commit48,
            None,
        ) || chain.digest() != packet.chain_digest()
            || PortalHandoff::at_boundary(
                p.portal,
                directory,
                self.scope,
                &self.terms,
                paid as u32,
                digest,
            )?
            .lookup(lease)?
                != Some(grant)
        {
            return Err(invalid());
        }
        self.record.transfer = Some(Transfer {
            donor_calls: n,
            paid,
            era: now,
            grant,
            chain: chain.digest(),
        });
        self.record.observed = now;
        Ok(())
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
        let idx = usize::try_from(call.id())
            .ok()
            .and_then(|id| id.checked_sub(1))
            .ok_or_else(invalid)?;
        let (terms, paid, inherited) = self.position(idx)?;
        if authority(p, self.scope, &self.terms, self.successor.as_ref())? != self.record.authority
            || now < self.record.observed
            || call.inherited != inherited
            || call.tick != paid + 1
            || call.tick as u64 > terms.max_ticks
            || (idx != n && idx + 1 != n)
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
        let previous = self.record.calls.get(idx);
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
        if row.request(self.scope, &terms, paid, inherited) != live.request {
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
            if let (Some(directory), Some((_, digest))) = (p.publication, row.resolved) {
                let prior = if paid == 0 {
                    [0; 32]
                } else {
                    self.record.calls[idx - 1].resolved.ok_or_else(invalid)?.1
                };
                PortalHandoff::new(p.portal, directory).confirm_step(
                    handoff_predecessor(self.scope, &terms),
                    paid,
                    prior,
                    digest,
                )?;
            }
            self.record.calls[idx] = row;
        } else {
            if !matches!(live.status, PowercallStatus::Pending)
                || row.opened < self.record.observed
                || self.record.calls.last().is_some_and(|e| {
                    (paid > 0 && e.resolved.is_none())
                        || e.admission.prompt != row.admission.prompt
                        || e.admission.model != row.admission.model
                        || e.admission.temperature != row.admission.temperature
                })
            {
                return Err(invalid());
            }
            if let Some(cut) = self.record.transfer {
                if paid == 0 && cut.chain != row.admission.chain {
                    return Err(invalid());
                }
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
        if self.successor.is_some()
            || scope != self.scope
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
        use crate::bonsai_engine::stapled_prompt_digest_for_tokens;
        let skipped = self
            .record
            .transfer
            .and_then(|cut| (cut.donor_calls > cut.paid).then_some(cut.paid));
        if tokens.len() + usize::from(pending_offer.is_some()) + usize::from(skipped.is_some())
            != self.len()
        {
            return Err(invalid());
        }
        let prompt = stapled_prompt_digest_for_tokens(prompt);
        let mut chain = StapledStepChain::new(prompt);
        let selected = self
            .record
            .calls
            .iter()
            .enumerate()
            .filter_map(|(idx, e)| (Some(idx) != skipped).then_some(e));
        for (i, e) in selected.enumerate() {
            let a = &e.admission;
            if a.model != plan
                || a.prompt != prompt
                || a.temperature != temp
                || a.chain != chain.digest()
            {
                return Err(invalid());
            }
            if let Some(&token) = tokens.get(i) {
                if e.resolved.is_none() {
                    return Err(invalid());
                }
                chain.advance(i as u64, token);
                if self
                    .record
                    .transfer
                    .is_some_and(|cut| i + 1 == cut.paid && cut.chain != chain.digest())
                {
                    return Err(invalid());
                }
            } else if pending_offer.map(|o| o.0) != Some(a.commit) {
                return Err(invalid());
            }
        }
        if self
            .record
            .transfer
            .is_some_and(|cut| tokens.len() < cut.paid)
        {
            return Err(invalid());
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
        Self::new(p, scope, terms)?.restore_into(p, Order::Direct, data, key, pin)
    }

    /// Resume the donor only while both the next paid boundary and the
    /// lease-wide transfer index remain unoccupied. A partially published
    /// transfer already consumes its boundary. Its private recovery record
    /// must be reconciled instead of admitting a new donor payment.
    pub fn restore_donor<A: CallAuthenticator, F: FloorChecker>(
        p: &mut InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: [Pool5PayWordChannelTerms; 2],
        data: &[u8],
        key: &Digest,
        pin: Digest,
    ) -> Result<Self, InferenceError> {
        Self::new_network(p, scope, terms)?.restore_into(p, Order::Direct, data, key, pin)
    }

    /// Check the controller pin and authenticate the history independently
    /// of the transfer packet. Replay is read-only on the publication
    /// directory and refuses any newer continuation, including tick one.
    pub fn restore_network<A: CallAuthenticator, F: FloorChecker>(
        p: &mut InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: [Pool5PayWordChannelTerms; 2],
        packet: &GenerationHandoff,
        data: &[u8],
        key: &Digest,
        pin: Digest,
    ) -> Result<Self, InferenceError> {
        Self::new_network(p, scope, terms)?.restore_into(
            p,
            Order::Transferred(packet),
            data,
            key,
            pin,
        )
    }

    /// The transfer was published before its controller checkpoint was
    /// durable. Rebuild the independently pinned donor prefix, then observe
    /// the exact published grant at the independently supplied current slot.
    /// The successor must still be live and idle. The donor only supplies
    /// a previously confirmed receipt and may already be expired.
    /// Reconcile buyer journals separately and seal the returned history
    /// before admitting any successor work.
    #[allow(clippy::too_many_arguments)]
    pub fn recover_published<A: CallAuthenticator, F: FloorChecker>(
        p: &mut InferencePolicy<'_, A, F>,
        scope: Digest,
        terms: [Pool5PayWordChannelTerms; 2],
        packet: &GenerationHandoff,
        data: &[u8],
        key: &Digest,
        pin: Digest,
        observed_slot: u64,
    ) -> Result<Self, InferenceError> {
        if observed_slot >= terms[1].expiry_slot {
            return Err(invalid());
        }
        Self::new_network(p, scope, terms)?.restore_into(
            p,
            Order::Published(packet, observed_slot),
            data,
            key,
            pin,
        )
    }

    fn restore_into<A: CallAuthenticator, F: FloorChecker>(
        mut self,
        p: &mut InferencePolicy<'_, A, F>,
        order: Order<'_>,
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
        if record.authority != self.record.authority
            || record.initial != self.record.initial
            || record.observed < record.initial
            || record.observed >= self.successor.unwrap_or(self.terms).expiry_slot
            || (record.transfer.is_none() && record.observed >= self.terms.expiry_slot)
            || record.calls.len() > MAX_GENERATION_STEPS + usize::from(record.transfer.is_some())
            || record.transfer.is_some() != matches!(order, Order::Transferred(_))
        {
            return Err(invalid());
        }
        // Reject a stale prefix before cloning the controller or issuing
        // any calls. Check again after replay because another controller
        // can publish while the authenticated journal is being read.
        self.confirm_tip(p, &record, matches!(order, Order::Published(..)))?;
        // Only these two tables change during admission and callbacks.
        let portal = p.portal.clone();
        let soons = p.lair.soons.clone();
        if let Err(e) = self.replay(p, record, order) {
            *p.portal = portal;
            p.lair.soons = soons;
            return Err(e);
        }
        Ok(self)
    }

    fn confirm_tip<A: CallAuthenticator, F: FloorChecker>(
        &self,
        p: &InferencePolicy<'_, A, F>,
        record: &Record,
        published: bool,
    ) -> Result<(), InferenceError> {
        let Some(successor) = self.successor else {
            return Ok(());
        };
        let order = PortalHandoff::new(p.portal, p.publication.ok_or_else(invalid)?);
        let (active, start) = match record.transfer {
            Some(cut) => (successor, cut.donor_calls),
            None if published => (successor, record.calls.len()),
            None => {
                order.confirm_tip(handoff_predecessor(self.scope, &successor), 0)?;
                (self.terms, 0)
            }
        };
        let rows = record.calls.get(start..).ok_or_else(invalid)?;
        // Only the last call of the active lease can be unresolved.
        let paid = rows.len() - usize::from(rows.last().is_some_and(|e| e.resolved.is_none()));
        order.confirm_tip(handoff_predecessor(self.scope, &active), paid as u32)
    }

    fn replay<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        p: &mut InferencePolicy<'_, A, F>,
        record: Record,
        order: Order<'_>,
    ) -> Result<(), InferenceError> {
        let loser = match order {
            Order::Transferred(packet) | Order::Published(packet, _) => {
                let paid = packet.tokens().len();
                let donor_calls = record
                    .transfer
                    .map_or(record.calls.len(), |t| t.donor_calls);
                (donor_calls == paid + 1).then_some(donor_calls as u64)
            }
            Order::Direct => None,
        };
        let advance =
            |portal: &mut AnchorPortalHost, era, latest| advance(portal, era, latest, loser);
        for e in record.calls {
            let (terms, paid, inherited) = self.position(self.len())?;
            let req = e.request(self.scope, &terms, paid, inherited);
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
                publication_pin: p.publication_pin(),
                request_port_commit48: handle.request_port_commit48,
                header: soon.header,
                nonce: e.nonce,
                tick: paid + 1,
                inherited,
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
            if let Some(cut) = record.transfer {
                if self.len() == cut.donor_calls {
                    advance(p.portal, cut.era, record.observed)?;
                    let Order::Transferred(packet) = order else {
                        return Err(invalid());
                    };
                    self.transfer(p, packet)?;
                    if self.record.transfer != Some(cut) {
                        return Err(invalid());
                    }
                }
            }
        }
        advance(p.portal, record.observed, record.observed)?;
        if self.record.transfer != record.transfer {
            return Err(invalid());
        }
        self.record.observed = record.observed;
        if let Order::Published(packet, now) = order {
            advance(p.portal, now, now)?;
            self.transfer(p, packet)?;
        }
        self.confirm_tip(p, &self.record, false)
    }
}

fn advance(
    portal: &mut AnchorPortalHost,
    era: u64,
    latest: u64,
    loser: Option<u64>,
) -> Result<(), InferenceError> {
    if era < portal.current_era() || era > latest {
        return Err(invalid());
    }
    if era > portal.current_era() {
        let refunds = portal.advance_era(era).map_err(fault)?;
        // A losing donor request may expire as the successor advances.
        // Its zero-value timeout is the only admissible clock side effect.
        match refunds.as_slice() {
            [] => {}
            [r] if Some(r.soon_id) == loser && r.attached_asset == 0 && r.refunded_amount == 0 => {}
            _ => return Err(invalid()),
        }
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
