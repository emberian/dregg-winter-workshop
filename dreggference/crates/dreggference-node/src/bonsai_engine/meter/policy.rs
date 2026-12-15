//! Local policy for a single outstanding inference step. Pool5 already
//! holds the funds, so no value moves through the callback itself.
//! The reference host uses the pool slot as its era.
use super::{
    engine_err, sha256, InferenceError, InferenceMeter, TabTickFrame, VrfServerCommitment,
};
use panzk_zkvm::{
    anchor_powercall::{
        AnchorPortalHost, AsyncPowercallHandle, AsyncPowercallRequest, PowercallStatus,
    },
    bushel_host::{CallAuthenticator, FloorChecker},
    captp_vat::{MembraneId, MembraneRegistry},
    lair::Lair,
    soonvar::{SoonError, SoonPortHeader, SoonResolutionWitness, SoonState},
    zolean::BusPortDir,
};

pub struct InferencePolicy<'a, A: CallAuthenticator, F: FloorChecker> {
    pub portal: &'a mut AnchorPortalHost,
    pub lair: &'a mut Lair<A, F>,
    pub registry: &'a MembraneRegistry,
    pub membrane: MembraneId,
    pub constraint_book: [u8; 50],
}

/// The controller retains this handle. Only the challenge goes to the worker.
pub struct InferenceCall {
    handle: AsyncPowercallHandle,
    header: SoonPortHeader,
    nonce: [u8; 32],
    tick: u32,
}

impl InferenceCall {
    pub fn nonce(&self) -> [u8; 32] {
        self.nonce
    }
    fn result_salt(&self, digest: &[u8; 32]) -> [u64; 4] {
        words(sha256(&[
            b"DRGRPLY1/result/v2",
            &self.handle.request_port_commit48,
            &self.tick.to_le_bytes(),
            digest,
        ]))
    }

    pub fn id(&self) -> u64 {
        self.handle.soon_id
    }
}

fn words(digest: [u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(digest[i * 8..i * 8 + 8].try_into().unwrap()))
}

fn fault(err: impl std::fmt::Debug) -> InferenceError {
    engine_err(format!("inference request: {err:?}"))
}

impl<A: CallAuthenticator, F: FloorChecker> InferencePolicy<'_, A, F> {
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

    pub fn request(
        &mut self,
        client: &mut InferenceMeter,
        commit: VrfServerCommitment,
    ) -> Result<InferenceCall, InferenceError> {
        self.check_policy()?;
        let now = self.portal.current_era();
        let nonce = client.challenge(commit, now)?;
        let terms = client.terms();
        let scope = client.channel.current_voucher().allowance_id;
        let salt = words(sha256(&[b"DRGRPLY1/request", &nonce]));
        let payload = sha256(&[
            b"DRGRPLY1/step",
            &scope,
            &terms.app_tag(),
            &client.model_plan,
            &client.replay.chain().digest(),
            &client.released().to_le_bytes(),
            &client.temperature_q16.to_le_bytes(),
            &commit.0,
            &nonce,
        ]);
        let req = AsyncPowercallRequest {
            caller: terms.payer_refund_owner_root,
            target_cell_or_class: terms.payee_owner_root,
            method_tag: sha256(&[b"DRGRPLY1/verified-step/v1"]),
            payload: payload.to_vec(),
            attached_asset: 0,
            attached_amount: 0,
            return_asset: 0,
            min_return_floor: 0,
            expiry_era: terms.expiry_slot,
            callback_target: terms.payer_refund_owner_root,
            bus_salt: salt,
        };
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
                    handle,
                    header: record.header,
                    tick: client.released() + 1,
                    nonce,
                })
            });
        if opened.is_ok() {
            if let Err(err) = client.save_pending() {
                self.lair.soons = previous_soons;
                return Err(err);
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
            || portal.request_port_commit48 != call.handle.request_port_commit48
            || response_port_digest != value.resolved_port.commit
            || !record
                .header
                .verify_port(&value.resolved_port, call.result_salt(&digest))
        {
            return Err(fail());
        }
        Ok((call.tick, digest))
    }

    /// Portal liveness and the authoritative membrane are checked before
    /// touching replay state. Stage the response under both checks. The
    /// zero-value callback has no balance arithmetic left after staging.
    pub fn fulfill(
        &mut self,
        client: &mut InferenceMeter,
        call: &InferenceCall,
        response: Vec<u8>,
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        if client.pending.map(|(_, n)| n) != Some(call.nonce)
            || call.header.constraint_book_vk != self.constraint_book
        {
            return Err(engine_err("unexpected inference callback"));
        }
        self.check_policy()?;
        let now = self.portal.current_era();
        let ancestor = call.handle.request_port_commit48;
        let digest = sha256(&[&response]);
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
                            let payment = client.accept(response, now).map_err(|e| {
                                refusal = Some(e);
                                SoonError::ConstraintRefused("Bonsai replay or payment failed")
                            })?;
                            result = Some(payment);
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
        result.ok_or_else(|| engine_err("missing inference payment"))
    }
}
