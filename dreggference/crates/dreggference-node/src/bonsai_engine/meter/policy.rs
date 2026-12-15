//! Local policy for a single outstanding inference step. Pool5 already
//! holds the funds, so no value moves through the callback itself.
//! The reference host uses the pool slot as its era.
use super::{
    engine_err, sha256, InferenceError, InferenceMeter, TabTickFrame, VrfServerCommitment,
};
use panzk_zkvm::{
    anchor_powercall::{AnchorPortalHost, AsyncPowercallHandle, AsyncPowercallRequest},
    bushel_host::{CallAuthenticator, FloorChecker},
    captp_vat::{MembraneId, MembraneRegistry},
    lair::Lair,
    soonvar::{SoonError, SoonPortHeader, SoonResolutionWitness},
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
}

impl InferenceCall {
    pub fn nonce(&self) -> [u8; 32] {
        self.nonce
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
                    nonce,
                })
            });
        if opened.is_ok() {
            *self.portal = staged;
        } else {
            client.pending = None;
        }
        opened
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
        let output = words(sha256(&[b"DRGRPLY1/result", &ancestor, &response]));
        let port = call
            .header
            .commit_port(BusPortDir::Export, output)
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
                        0,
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
