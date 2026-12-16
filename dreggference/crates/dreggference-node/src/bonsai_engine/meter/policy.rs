//! Local policy for a single outstanding inference step. Pool5 already
//! holds the funds, so no value moves through the callback itself.
//! The reference host uses the pool slot as its era.
mod controller;
pub use controller::ControllerHistory;

use super::{
    engine_err, sha256, InferenceError, InferenceMeter, TabTickFrame, VrfServerCommitment,
};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
use panzk_zkvm::{
    anchor_powercall::{AnchorPortalHost, AsyncPowercallRequest, PowercallStatus},
    bushel_host::{CallAuthenticator, FloorChecker},
    captp_vat::{MembraneId, MembraneRegistry},
    lair::Lair,
    soonvar::{SoonError, SoonPortHeader, SoonResolutionWitness, SoonState},
    zolean::BusPortDir,
};
use std::path::Path;

/// Stable name for the donor right. All checkpoints of the same funded
/// channel compete for the same slot, even on different controllers. The
/// tick, prior grant, request, response, generation and receiving lease are
/// bound by the *candidate* digest, never by the key of the race.
pub fn handoff_predecessor(scope: [u8; 32], donor: &Pool5PayWordChannelTerms) -> [u8; 32] {
    sha256(&[b"DRGHNDO1/predecessor", &scope, &donor.app_tag()])
}

/// Shared, authenticated, write-once decision for one predecessor.
/// All controllers must use the same ordering authority. A local map can
/// simulate the contract but cannot prevent two hosts from forking it.
pub trait HandoffWinner {
    /// The winner and the payment callback must share the same order.
    fn validate_publication(&self, directory: Option<&Path>) -> Result<(), InferenceError>;

    /// Authorities must share the policy's kernel namespace.
    fn validate_kernel(&self, kernel: [u8; 32]) -> Result<(), InferenceError>;

    /// A shared continuation and transfer order must target the exact
    /// checkpoint authenticated by the resolved Powercall.
    fn validate_boundary(
        &self,
        predecessor: [u8; 32],
        paid: u32,
        response: [u8; 32],
    ) -> Result<(), InferenceError>;

    /// `Ok(None)` means confirmed absence. Unavailable or unverifiable
    /// state must return an error and cannot authorize another publication.
    fn lookup(&self, predecessor: [u8; 32]) -> Result<Option<[u8; 32]>, InferenceError>;

    /// Atomically install the candidate only on absence. Return the durable
    /// winner or refuse if another candidate won a concurrent attempt.
    fn choose(
        &mut self,
        predecessor: [u8; 32],
        candidate: [u8; 32],
    ) -> Result<[u8; 32], InferenceError>;
}

/// Existing retirement and link effects can only be reconciled against
/// an already-published decision. Never recreate missing authority from
/// a local journal. A lost reply or failed readback can safely retry.
pub(super) fn confirm_winner(
    authority: &mut (impl HandoffWinner + ?Sized),
    predecessor: [u8; 32],
    candidate: [u8; 32],
    retired: bool,
) -> Result<(), InferenceError> {
    let winner = match authority.lookup(predecessor)? {
        Some(winner) => winner,
        None if retired => return Err(engine_err("missing decision for retired donor")),
        None => {
            let winner = authority.choose(predecessor, candidate)?;
            if authority.lookup(predecessor)? != Some(winner) {
                return Err(engine_err("unconfirmed handoff decision"));
            }
            winner
        }
    };
    if winner != candidate {
        return Err(engine_err("another successor won the handoff"));
    }
    Ok(())
}

pub struct InferencePolicy<'a, A: CallAuthenticator, F: FloorChecker> {
    /// One trusted publication directory for the entire controller.
    /// None is for isolated, non-transferable sessions only.
    pub publication: Option<&'a Path>,
    pub portal: &'a mut AnchorPortalHost,
    pub lair: &'a mut Lair<A, F>,
    pub registry: &'a MembraneRegistry,
    pub membrane: MembraneId,
    pub constraint_book: [u8; 50],
}

/// The controller retains this handle. Only the challenge goes to the worker.
pub struct InferenceCall {
    admission: Option<controller::Admission>,
    publication_pin: Option<[u8; 32]>,
    request_port_commit48: [u8; 48],
    header: SoonPortHeader,
    nonce: [u8; 32],
    tick: u32,
    inherited: Option<[u8; 32]>,
}

impl InferenceCall {
    // A locator authenticates the retained handle. The wheel snapshot
    // belongs to admission and is never needed to identify this call.
    pub(crate) fn local_tick(&self) -> u32 {
        self.tick
    }

    pub(crate) fn recovery_pin(&self) -> [u8; 32] {
        sha256(&[
            b"DRGRPLY2/call-recovery/v2",
            &self.publication_pin.unwrap_or_default(),
            &self.request_port_commit48,
            &self.id().to_le_bytes(),
            &self.header.payload_words().map(u64::to_le_bytes).concat(),
            &self.tick.to_le_bytes(),
            &self.nonce,
        ])
    }

    pub fn nonce(&self) -> [u8; 32] {
        self.nonce
    }
    fn result_salt(&self, digest: &[u8; 32]) -> [u64; 4] {
        words(sha256(&[
            b"DRGRPLY2/result/v2",
            &self.request_port_commit48,
            &self.tick.to_le_bytes(),
            digest,
        ]))
    }

    pub fn handoff_digest(&self) -> Option<[u8; 32]> {
        self.inherited
    }

    pub fn id(&self) -> u64 {
        self.header.soon_id
    }
}

fn words(digest: [u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(digest[i * 8..i * 8 + 8].try_into().unwrap()))
}

fn fault(err: impl std::fmt::Debug) -> InferenceError {
    engine_err(format!("inference request: {err:?}"))
}

/// Shared by the caller and the independent audit path. The payment tick is
/// local to this lease. The selection chain spans the entire generation.
#[allow(clippy::too_many_arguments)]
pub(super) fn step_request(
    scope: [u8; 32],
    terms: &Pool5PayWordChannelTerms,
    model_plan: [u8; 32],
    chain_digest: [u8; 32],
    paid: u32,
    temperature_q16: u32,
    commit: VrfServerCommitment,
    nonce: [u8; 32],
    handoff_digest: Option<[u8; 32]>,
) -> AsyncPowercallRequest {
    let payload = sha256(&[
        b"DRGRPLY2/step",
        &scope,
        &terms.app_tag(),
        &model_plan,
        &chain_digest,
        &paid.to_le_bytes(),
        &temperature_q16.to_le_bytes(),
        &commit.0,
        &nonce,
    ]);
    let payload = match handoff_digest {
        Some(pin) => sha256(&[b"DRGRPLY2/handoff-step/v1", &payload, &pin]),
        None => payload,
    };
    AsyncPowercallRequest {
        caller: terms.payer_refund_owner_root,
        target_cell_or_class: terms.payee_owner_root,
        method_tag: sha256(&[b"DRGRPLY2/verified-step/v1"]),
        payload: payload.to_vec(),
        attached_asset: 0,
        attached_amount: 0,
        return_asset: 0,
        min_return_floor: 0,
        expiry_era: terms.expiry_slot,
        callback_target: terms.payer_refund_owner_root,
        bus_salt: words(sha256(&[b"DRGRPLY2/request", &nonce])),
    }
}

impl<A: CallAuthenticator, F: FloorChecker> InferencePolicy<'_, A, F> {
    // Retained calls cannot move to an isolated controller or a
    // different publication order between admission and payment.
    fn publication_pin(&self) -> Option<[u8; 32]> {
        self.publication.map(|dir| {
            sha256(&[
                b"DRGHNDO1/publication/v1",
                &self.portal.vk_kernel(),
                dir.as_os_str().as_encoded_bytes(),
            ])
        })
    }

    // The Soonvar checks membership and revocation. Also pin which
    // controller and policy the membrane ID denotes in this registry.
    fn check_policy(&self) -> Result<(), InferenceError> {
        if !self.registry.get(self.membrane).is_some_and(|m| {
            m.controller_vat == self.lair.lair_id && m.policy_digest == self.constraint_book
        }) {
            return Err(engine_err("wrong inference policy or controller"));
        }
        Ok(())
    }

    /// Reattach a non-handoff client to an existing controller decision.
    /// Neither receipt nor promise is inserted by this read-only lookup.
    pub(crate) fn retained_call(
        &self,
        id: u64,
        tick: u32,
        nonce: [u8; 32],
        pin: [u8; 32],
    ) -> Result<(InferenceCall, [u8; 48]), InferenceError> {
        self.retained_handle(id, tick, nonce, pin, false)
    }

    // A paid donor receipt remains historical evidence for an already
    // published transfer. A pending callback or isolated client always
    // needs the live lease, including after controller reconstruction.
    fn retained_handle(
        &self,
        id: u64,
        tick: u32,
        nonce: [u8; 32],
        pin: [u8; 32],
        paid_donor: bool,
    ) -> Result<(InferenceCall, [u8; 48]), InferenceError> {
        self.check_policy()?;
        let fail = || engine_err("unavailable inference control history");
        let req = self.portal.async_powercall(id).ok_or_else(fail)?;
        let soon = self.lair.soons.get(id).ok_or_else(fail)?;
        if !self.registry.is_live(self.membrane)
            || soon.is_broken()
            || soon.membrane_stack != [self.membrane]
            || soon.header.constraint_book_vk != self.constraint_book
            || soon.header.soon_id != id
            || req.soon_id != id
            || req.request.request_port_commit48(id) != req.request_port_commit48
            || (req.request.expiry_era <= self.portal.current_era()
                && !(paid_donor
                    && self.publication.is_some()
                    && matches!(req.status, PowercallStatus::Fulfilled { .. })))
        {
            return Err(fail());
        }
        let call = InferenceCall {
            admission: None,
            publication_pin: self.publication_pin(),
            request_port_commit48: req.request_port_commit48,
            header: soon.header.clone(),
            nonce,
            tick,
            inherited: None,
        };
        if call.recovery_pin() != pin {
            return Err(fail());
        }
        match req.status {
            PowercallStatus::Pending if !soon.is_resolved() => {}
            PowercallStatus::Fulfilled { .. } => {
                self.checkpoint(&call)?;
            }
            _ => return Err(fail()),
        }
        Ok((call, req.request_port_commit48))
    }

    pub fn request(
        &mut self,
        client: &mut InferenceMeter,
        commit: VrfServerCommitment,
    ) -> Result<InferenceCall, InferenceError> {
        self.admit_request(client, commit, true)
    }

    /// Private preparation for the recorded buyer. It must persist the
    /// controller pin and finish the buyer write before exposing the nonce.
    pub(crate) fn request_staged(
        &mut self,
        client: &mut InferenceMeter,
        commit: VrfServerCommitment,
    ) -> Result<InferenceCall, InferenceError> {
        self.admit_request(client, commit, false)
    }

    fn admit_request(
        &mut self,
        client: &mut InferenceMeter,
        commit: VrfServerCommitment,
        persist: bool,
    ) -> Result<InferenceCall, InferenceError> {
        self.check_policy()?;
        let now = self.portal.current_era();
        let nonce = client.challenge(commit, now)?;
        let inherited = client.handoff_digest();
        let req = step_request(
            client.channel.current_voucher().allowance_id,
            client.terms(),
            client.model_plan,
            client.chain().digest(),
            client.released(),
            client.temperature_q16,
            commit,
            nonce,
            inherited,
        );
        let salt = req.bus_salt;
        let publication_pin = self.publication_pin();
        // Stage admission so a missing or revoked membrane cannot strand a
        // portal request. A failed admission consumes no challenge or tick.
        let mut staged = self.portal.clone();
        let previous_soons = self.lair.soons.clone();
        let opened = staged
            .powercall_send_async(req)
            .map_err(fault)
            .and_then(|handle| {
                // Soonvar's upper bound is inclusive. Portal expiry is exclusive.
                let record = self
                    .lair
                    .accept_powercall_async(
                        &handle,
                        self.registry,
                        self.constraint_book,
                        vec![self.membrane],
                        now,
                        handle.expiry_era - 1,
                        salt,
                    )
                    .map_err(fault)?;
                Ok(InferenceCall {
                    admission: Some(controller::Admission::capture(client, commit)),
                    publication_pin,
                    request_port_commit48: handle.request_port_commit48,
                    header: record.header,
                    tick: client.released() + 1,
                    inherited,
                    nonce,
                })
            });
        if opened.is_ok() {
            if persist {
                if let Err(err) = client.save_pending() {
                    self.lair.soons = previous_soons;
                    return Err(err);
                }
            }
            *self.portal = staged;
        } else {
            self.lair.soons = previous_soons;
            client.pending = None;
        }
        opened
    }

    /// Recover an independent pin for the client's local snapshot from a
    /// retained, resolved call. The controller must supply the most recent
    /// accepted handle for this channel. A historical receipt alone does
    /// not prove freshness.
    pub fn checkpoint(&self, call: &InferenceCall) -> Result<(u32, [u8; 32]), InferenceError> {
        let fail = || engine_err("unconfirmed inference checkpoint");
        if call.publication_pin != self.publication_pin() {
            return Err(fail());
        }
        let record = self.lair.soons.get(call.id()).ok_or_else(fail)?;
        let portal = self.portal.async_powercall(call.id()).ok_or_else(fail)?;
        let SoonState::Resolved(value) = &record.state else {
            return Err(fail());
        };
        let PowercallStatus::Fulfilled {
            response_port_digest,
            return_amount: 0,
        } = portal.status
        else {
            return Err(fail());
        };
        let mut digest = [0; 32];
        for (chunk, word) in digest.chunks_exact_mut(8).zip(value.output_words) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        if record.header != call.header
            || value.scalar_value != i128::from(call.tick)
            || portal.request_port_commit48 != call.request_port_commit48
            || response_port_digest != value.resolved_port.commit
            || !record
                .header
                .verify_port(&value.resolved_port, call.result_salt(&digest))
        {
            return Err(fail());
        }
        Ok((call.tick, digest))
    }

    /// Recheck the resolved source request and the live delegation on
    /// every attempt, including retries with both journal effects present.
    fn handoff_authority(
        &self,
        last: &InferenceCall,
        terms: [Pool5PayWordChannelTerms; 2],
    ) -> Result<(u32, [u8; 32]), InferenceError> {
        self.check_policy()?;
        let pin = self.checkpoint(last)?;
        let rec = self
            .lair
            .soons
            .get(last.id())
            .ok_or_else(|| engine_err("missing handoff receipt"))?;
        let portal = self
            .portal
            .async_powercall(last.id())
            .ok_or_else(|| engine_err("missing handoff call"))?;
        let SoonState::Resolved(value) = &rec.state else {
            return Err(engine_err("unresolved handoff call"));
        };
        let request = &portal.request;
        let now = self.portal.current_era();
        if rec.membrane_stack != [self.membrane]
            || !self.registry.is_live(self.membrane)
            || last.header.constraint_book_vk != self.constraint_book
            || request.request_port_commit48(last.id()) != last.request_port_commit48
            || request.caller != terms[0].payer_refund_owner_root
            || request.target_cell_or_class != terms[0].payee_owner_root
            || request.expiry_era != terms[0].expiry_slot
            || value.resolved_at_era < rec.header.open_era
            || value.resolved_at_era >= terms[0].expiry_slot
            || value.resolved_at_era > now
            || now >= terms[1].expiry_slot
        {
            return Err(engine_err("unconfirmed or stale generation handoff"));
        }
        Ok(pin)
    }

    /// Persist a private, authenticated transfer record before either
    /// client journal changes. Repeating the same intent is harmless. The
    /// returned pin identifies a candidate only. Several alternatives can
    /// be prepared. Release a grant only after handoff or recovery returns
    /// the winning packet.
    pub fn prepare_handoff(
        &self,
        source: &InferenceMeter<'_>,
        last_paid: &InferenceCall,
        successor: &InferenceMeter<'_>,
        record_path: &Path,
    ) -> Result<[u8; 32], InferenceError> {
        let pin = self.handoff_authority(last_paid, [*source.terms(), *successor.terms()])?;
        let packet = source.prepare_transfer(
            successor,
            pin,
            last_paid.inherited,
            &last_paid.request_port_commit48,
            record_path,
        )?;
        Ok(packet.digest())
    }

    /// Prepare the packet and confirm its shared selection before retiring
    /// the donor at the latest verified and paid boundary.
    /// The successor must have its own unspent, funded lease. After an
    /// error drop both sessions and reconcile with `recover_handoff`.
    pub fn handoff(
        &self,
        source: InferenceMeter<'_>,
        last_paid: &InferenceCall,
        successor: &mut InferenceMeter<'_>,
        record_path: &Path,
        winner: &mut (impl HandoffWinner + ?Sized),
    ) -> Result<super::handoff::GenerationHandoff, InferenceError> {
        let pin = self.handoff_authority(last_paid, [*source.terms(), *successor.terms()])?;
        let packet = source.prepare_transfer(
            successor,
            pin,
            last_paid.inherited,
            &last_paid.request_port_commit48,
            record_path,
        )?;
        let predecessor = handoff_predecessor(
            source.channel.current_voucher().allowance_id,
            source.terms(),
        );
        winner.validate_publication(self.publication)?;
        winner.validate_kernel(self.portal.vk_kernel())?;
        winner.validate_boundary(predecessor, pin.0, pin.1)?;
        confirm_winner(winner, predecessor, packet.digest(), false)?;
        source.transfer_into(successor, packet)
    }

    /// Reconcile the private transfer record with both buyer snapshots.
    /// Supply the latest authenticated source call, original job and
    /// independently checked funding terms in donor/successor order. The
    /// caller must guard against rollback of the controller and journals.
    /// No model pass, new tick, or worker assistance is needed.
    #[allow(clippy::too_many_arguments)]
    pub fn recover_handoff(
        &self,
        last_paid: &InferenceCall,
        scope: [u8; 32],
        terms: [Pool5PayWordChannelTerms; 2],
        outboxes: [&Path; 2],
        custody: [&[u8; 32]; 2],
        plan: [u8; 32],
        prompt: &[u32],
        temperature_q16: u32,
        record_path: &Path,
        winner: &mut (impl HandoffWinner + ?Sized),
    ) -> Result<super::handoff::GenerationHandoff, InferenceError> {
        let pin = self.handoff_authority(last_paid, terms)?;
        winner.validate_publication(self.publication)?;
        winner.validate_kernel(self.portal.vk_kernel())?;
        winner.validate_boundary(handoff_predecessor(scope, &terms[0]), pin.0, pin.1)?;
        InferenceMeter::recover_transfer(
            scope,
            terms,
            outboxes,
            custody,
            plan,
            prompt,
            temperature_q16,
            record_path,
            pin,
            last_paid.inherited,
            &last_paid.request_port_commit48,
            winner,
        )
    }

    /// Verify inside the policy callback. Only a confirmed receipt can
    /// publish a payment. After an interrupted payment write, reopen the
    /// pending snapshot and submit the same bytes and retained call here.
    /// The already resolved callback must agree before replay can proceed.
    pub fn fulfill(
        &mut self,
        client: &mut InferenceMeter,
        call: &InferenceCall,
        response: Vec<u8>,
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        self.fulfill_recorded(client, call, response, |_, _| Ok(()))
    }

    /// Persist the controller resolution before releasing payment. After
    /// storage failure reopen against the pending snapshot and retry.
    pub(crate) fn fulfill_recorded(
        &mut self,
        client: &mut InferenceMeter,
        call: &InferenceCall,
        response: Vec<u8>,
        saved: impl FnOnce(&Self, &InferenceCall) -> Result<(), String>,
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        let directory = self.publication;
        if call.publication_pin != self.publication_pin() {
            return Err(engine_err("changed inference publication authority"));
        }
        if call.tick != client.released() + 1
            || call.inherited != client.handoff_digest()
            || client.pending.map(|(_, n)| n) != Some(call.nonce)
            || call.header.constraint_book_vk != self.constraint_book
        {
            return Err(engine_err("unexpected inference callback"));
        }
        self.check_policy()?;
        let now = self.portal.current_era();
        let ancestor = call.request_port_commit48;
        let digest = sha256(&[&response]);
        if let Ok(confirmed) = self.checkpoint(call) {
            if confirmed != (call.tick, digest) {
                return Err(engine_err("response differs from confirmed Powercall"));
            }
            let record = self.lair.soons.get(call.id()).expect("checked receipt");
            if record.membrane_stack != [self.membrane] || !self.registry.is_live(self.membrane) {
                return Err(engine_err("inactive inference membrane"));
            }
            let verdict = client.verify_response(response, now)?;
            if let Some(dir) = directory {
                super::PortalHandoff::new(self.portal, dir).confirm_step(
                    handoff_predecessor(
                        client.channel.current_voucher().allowance_id,
                        client.terms(),
                    ),
                    client.released(),
                    client.last_response_digest(),
                    digest,
                )?;
            }
            saved(self, call).map_err(engine_err)?;
            return client.pay_confirmed(verdict, digest);
        }
        let output = words(digest);
        let port = call
            .header
            .commit_port(BusPortDir::Export, call.result_salt(&digest))
            .map_err(fault)?
            .0;
        let witness = SoonResolutionWitness {
            causal_ancestor_commit48: Some(ancestor),
            ..Default::default()
        };
        // Publication only uses the kernel namespace. The portal is
        // exclusively borrowed during its callback, so open a stateless
        // peer instead of copying the entire call history into it.
        let peer = directory
            .map(|dir| {
                AnchorPortalHost::new(self.portal.vk_kernel(), now, 6, false)
                    .map(|host| (host, dir))
                    .map_err(fault)
            })
            .transpose()?;
        let mut result = None;
        let mut refusal = None;
        let callback =
            self.portal
                .fulfill_powercall(call.id(), 0, port.commit, |id, request, _, _| {
                    if *request != ancestor {
                        return false;
                    }
                    let resolved = self.lair.soons.resolve_staged(
                        id,
                        &call.header,
                        &[self.membrane],
                        self.registry,
                        now,
                        i128::from(call.tick),
                        output,
                        None,
                        &witness,
                        |_, _| {
                            let verdict = client.verify_response(response, now).map_err(|e| {
                                refusal = Some(e);
                                SoonError::ConstraintRefused("Bonsai replay failed")
                            })?;
                            if let Some((host, dir)) = &peer {
                                super::PortalHandoff::new(host, dir)
                                    .continue_step(
                                        client.channel.current_voucher().allowance_id,
                                        client.terms(),
                                        client.released(),
                                        client.last_response_digest(),
                                        digest,
                                    )
                                    .map_err(|e| {
                                        refusal = Some(e);
                                        SoonError::ConstraintRefused(
                                            "inference boundary publication failed",
                                        )
                                    })?;
                            }
                            result = Some(verdict);
                            Ok(port)
                        },
                    );
                    match resolved {
                        Ok(_) => true,
                        Err(e) => {
                            refusal.get_or_insert_with(|| fault(e));
                            false
                        }
                    }
                });
        if let Some(err) = refusal {
            return Err(err);
        }
        callback.map_err(fault)?;
        let verdict = result.ok_or_else(|| engine_err("missing inference verdict"))?;
        if self.checkpoint(call)? != (call.tick, digest) {
            return Err(engine_err("inference receipt mismatch"));
        }
        saved(self, call).map_err(engine_err)?;
        client.pay_confirmed(verdict, digest)
    }
}
