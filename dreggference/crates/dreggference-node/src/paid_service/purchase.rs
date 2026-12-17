//! Registered purchases use checked funding and serving identity.
use super::session::{SessionChallenge, SessionResponse, VerifiedSession};
use super::{ClientFrontier, FundingSummary, LiveLease, PaidClient, PaidVerifier, PaidWorker};
use crate::bonsai_engine::meter::{ControllerHistory, InferencePolicy, VrfServerCommitment};
use dreggference_wire::tab_voucher::TabTickVoucher;
use panzk_zkvm::bushel_host::{CallAuthenticator, FloorChecker};
use std::path::Path;
type Word = [u8; 32];
/// Transport observations are untrusted until checked against the buyer's
/// issued frame and complete independently verified token prefix.
pub struct WorkerPaymentHistory {
    pub leaf: Word,
    pub index: u64,
    pub voucher: TabTickVoucher,
    pub accepted_tokens: Vec<u32>,
}

/// The same buyer verification path serves local workers and remote transports.
/// Implementations must preserve exact nonce/response retries. A successful
/// transport acknowledgement alone never confirms payment delivery.
pub trait ServingWorker {
    fn authenticate_session(
        &mut self,
        challenge: &SessionChallenge,
    ) -> Result<SessionResponse, String>;
    fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, String>;
    fn respond(&mut self, nonce: Word, slot: u64) -> Result<Vec<u8>, String>;
    fn payment_history(&mut self) -> Result<WorkerPaymentHistory, String>;
    fn reconcile_payment(
        &mut self,
        frame: &[u8],
        expected_tick: u32,
        digest: Word,
    ) -> Result<bool, String>;
}

impl ServingWorker for PaidWorker<'_> {
    fn authenticate_session(
        &mut self,
        challenge: &SessionChallenge,
    ) -> Result<SessionResponse, String> {
        PaidWorker::authenticate_session(self, challenge)
    }
    fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, String> {
        PaidWorker::offer(self, slot)
    }
    fn respond(&mut self, nonce: Word, slot: u64) -> Result<Vec<u8>, String> {
        PaidWorker::respond(self, nonce, slot)
    }
    fn payment_history(&mut self) -> Result<WorkerPaymentHistory, String> {
        let (leaf, index) = self.lease_identity();
        Ok(WorkerPaymentHistory {
            leaf,
            index,
            voucher: self.voucher(),
            accepted_tokens: self.accepted_tokens().to_vec(),
        })
    }
    fn reconcile_payment(
        &mut self,
        frame: &[u8],
        expected_tick: u32,
        digest: Word,
    ) -> Result<bool, String> {
        PaidWorker::reconcile_payment(self, frame, expected_tick, digest)
    }
}

#[derive(Clone, Debug)]
pub struct PurchaseRequest {
    pub prompt: Vec<u32>,
    pub temperature_q16: u32,
    pub steps: u32,
    pub max_ticks: u32,
    pub unit_price: u64,
    pub budget: u64,
    pub expiry_slot: u64,
    pub scope: Word,
    pub asset: Word,
    pub worker: Word,
    pub buyer: Word,
}
impl PurchaseRequest {
    pub fn reservation(&self) -> Result<u64, String> {
        if self.prompt.is_empty()
            || self.steps == 0
            || self.steps > self.max_ticks
            || self.max_ticks as usize > super::POOL5_PAYWORD_DEFAULT_MAX_STEPS
            || self.unit_price == 0
            || self.expiry_slot == 0
            || self.scope == [0; 32]
            || self.worker == [0; 32]
            || self.buyer == [0; 32]
            || self.worker == self.buyer
        {
            return Err("invalid registered purchase request".into());
        }
        let amount = self
            .unit_price
            .checked_mul(u64::from(self.max_ticks))
            .ok_or("reservation overflow")?;
        if amount > self.budget {
            return Err("reservation exceeds buyer budget".into());
        }
        Ok(amount)
    }
}
#[derive(Debug, PartialEq, Eq)]
pub struct StepResult {
    pub token: u32,
    pub tick: u32,
    pub paid_total: u64,
    pub done: bool,
}
pub struct Purchase<'a> {
    request: PurchaseRequest,
    client: PaidClient<'a>,
    receipt_hold: Option<Word>,
    lease: Option<&'a LiveLease>,
    approval: Option<FundingSummary>,
    recovery_required: bool,
}
impl<'a> Purchase<'a> {
    /// Buy this order as an open run: every receipt names `lease`, and step `i` is drawn with
    /// `draws[i] = (client, server)` (`market_rpc::OpenRun`). Set it on every opening of the
    /// purchase, before its first step; it cannot change.
    pub fn set_open_run(&mut self, lease: Word, draws: Vec<(Word, Word)>) -> Result<(), String> {
        self.client.set_open_run(lease, draws)
    }

    pub fn new(
        model: &'a PaidVerifier<'a>,
        request: &PurchaseRequest,
        outbox: &Path,
        custody: &Word,
    ) -> Result<Self, String> {
        request.reservation()?;
        let client = PaidClient::new(
            model,
            &request.prompt,
            request.temperature_q16,
            request.scope,
            request.max_ticks,
            request.unit_price,
            request.expiry_slot,
            request.worker,
            request.buyer,
            outbox,
            custody,
        )?;
        Ok(Self {
            request: request.clone(),
            client,
            lease: None,
            receipt_hold: None,
            approval: None,
            recovery_required: false,
        })
    }
    /// Reconnect to the same funded purchase using the existing controller's
    /// independently checked frontier. This never approves or funds a new lease.
    /// The frontier is borrowed so authentication or journal failures retain
    /// the caller's authority to retry recovery.
    #[allow(clippy::too_many_arguments)]
    pub fn resume<A: CallAuthenticator, F: FloorChecker>(
        model: &'a PaidVerifier<'a>,
        request: &PurchaseRequest,
        lease: &'a LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &InferencePolicy<'_, A, F>,
        frontier: &ClientFrontier,
        session: &VerifiedSession,
    ) -> Result<Self, String> {
        Self::check_request_lease(request, lease)?;
        let client = PaidClient::resume(
            model,
            &request.prompt,
            request.temperature_q16,
            lease,
            outbox,
            custody,
            policy,
            frontier.clone(),
        )?;
        session.check_lease(lease, client.plan_digest(), policy.portal.current_era())?;
        if client.tokens().len() > request.steps as usize {
            return Err("retained purchase exceeds requested output length".into());
        }
        Ok(Self {
            request: request.clone(),
            client,
            lease: Some(lease),
            receipt_hold: session.receipt_hold(),
            approval: None,
            recovery_required: false,
        })
    }

    fn check_request_lease(request: &PurchaseRequest, lease: &LiveLease) -> Result<(), String> {
        request.reservation()?;
        if lease.scope != request.scope
            || lease.asset != request.asset
            || lease.terms.max_ticks != u64::from(request.max_ticks)
            || lease.terms.unit_price != request.unit_price
            || lease.terms.expiry_slot != request.expiry_slot
            || lease.terms.payee_owner_root != request.worker
            || lease.terms.payer_refund_owner_root != request.buyer
        {
            return Err("retained purchase differs from funded lease".into());
        }
        Ok(())
    }

    /// Seal controller authority together with the payer frontier. The returned
    /// pin must be retained independently of the candidate checkpoint bytes.
    pub fn checkpoint<A: CallAuthenticator, F: FloorChecker>(
        &self,
        policy: &InferencePolicy<'_, A, F>,
        history: &mut ControllerHistory,
        custody: &Word,
    ) -> Result<(Vec<u8>, Word), String> {
        self.client.checkpoint(policy, history, custody)
    }

    /// Restore a durable buyer and its controller from the original genesis.
    /// Supply a freshly admitted lease and an independently retained latest pin.
    #[allow(clippy::too_many_arguments)]
    pub fn resume_recorded<A: CallAuthenticator, F: FloorChecker>(
        model: &'a PaidVerifier<'a>,
        request: &PurchaseRequest,
        lease: &'a LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &mut InferencePolicy<'_, A, F>,
        bytes: &[u8],
        pin: Word,
        session: &VerifiedSession,
    ) -> Result<(Self, ControllerHistory), String> {
        Self::check_request_lease(request, lease)?;
        session.check_lease(lease, model.plan_digest(), lease.observed_slot)?;
        let portal = policy.portal.clone();
        let soons = policy.lair.soons.clone();
        let (client, history) = PaidClient::resume_recorded(
            model,
            &request.prompt,
            request.temperature_q16,
            lease,
            outbox,
            custody,
            policy,
            bytes,
            pin,
        )?;
        if client.tokens().len() > request.steps as usize {
            *policy.portal = portal;
            policy.lair.soons = soons;
            return Err("retained purchase exceeds requested output length".into());
        }
        Ok((
            Self {
                request: request.clone(),
                client,
                lease: Some(lease),
                receipt_hold: session.receipt_hold(),
                approval: None,
                recovery_required: false,
            },
            history,
        ))
    }

    /// Release the local journal lock while retaining references to the live
    /// controller. Use ClientFrontier sealing when crossing a process boundary.
    pub fn into_frontier(self) -> Result<ClientFrontier, String> {
        self.client.into_frontier()
    }
    /// Repeated display reads preserve the consent nonce. This immutable
    /// purchase request has no edit operation requiring a refreshed grant.
    pub fn approval(&mut self) -> Result<FundingSummary, String> {
        if let Some(summary) = &self.approval {
            return Ok(summary.clone());
        }
        let summary = self.client.approval_summary(self.request.asset)?;
        self.approval = Some(summary.clone());
        Ok(summary)
    }

    /// Recover consent before funding was observed. The caller must load the
    /// grant from authenticated storage with an independently retained pin.
    /// Existing paid or pending journals are rejected by the client meter;
    /// those require `resume` with the controller's actual frontier instead.
    pub fn resume_approved(
        model: &'a PaidVerifier<'a>,
        request: &PurchaseRequest,
        outbox: &Path,
        custody: &Word,
        approved: &FundingSummary,
    ) -> Result<Self, String> {
        if request.reservation()? != approved.amount
            || request.scope != approved.scope
            || request.asset != approved.asset
            || u64::from(request.max_ticks) != approved.terms.max_ticks
            || request.unit_price != approved.terms.unit_price
            || request.expiry_slot != approved.terms.expiry_slot
            || request.worker != approved.terms.payee_owner_root
            || request.buyer != approved.terms.payer_refund_owner_root
        {
            return Err("retained approval differs from purchase request".into());
        }
        let client = PaidClient::resume_approved(
            model,
            &request.prompt,
            request.temperature_q16,
            outbox,
            custody,
            approved,
        )?;
        Ok(Self {
            request: request.clone(),
            client,
            lease: None,
            receipt_hold: None,
            approval: Some(approved.clone()),
            recovery_required: false,
        })
    }
    /// Record the caller's explicit consent before submitting a funding action.
    pub fn approve(&mut self, approval: &FundingSummary) -> Result<(), String> {
        if approval.amount != self.request.reservation()? {
            return Err("approval reservation differs".into());
        }
        self.client.approve(approval)
    }
    /// Attach an independently observed funding result after authenticating the
    /// selected serving operator. Failed binding can be retried with a new observation.
    /// `now` is the caller's trusted current slot, not wall time or a provider's
    /// claim. Funding admission and timeout exits retain their own clock checks.
    pub fn bind(
        &mut self,
        lease: &'a LiveLease,
        session: &VerifiedSession,
        now: u64,
    ) -> Result<(), String> {
        session.check_lease(lease, self.client.plan_digest(), now)?;
        self.client.bind(lease)?;
        self.lease = Some(lease);
        self.receipt_hold = session.receipt_hold();
        Ok(())
    }
    pub fn terms(&self) -> &super::Pool5PayWordChannelTerms {
        self.client.terms()
    }
    pub fn plan_digest(&self) -> Word {
        self.client.plan_digest()
    }
    pub fn acknowledged_ticks(&self) -> u32 {
        self.client.acknowledged_ticks()
    }
    pub fn tokens(&self) -> &[u32] {
        self.client.tokens()
    }
    pub fn into_client(self) -> PaidClient<'a> {
        self.client
    }
    /// Reconcile an issued payment before requesting further work.
    /// Calling again after the requested output count returns an explicit
    /// completion error and cannot request or pay for an additional token.
    pub fn execute_next<A: CallAuthenticator, F: FloorChecker, W: ServingWorker + ?Sized>(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        worker: &mut W,
        challenge: SessionChallenge,
    ) -> Result<StepResult, String> {
        self.execute_next_inner(policy, worker, challenge, None)
    }

    /// Persist admission before exposing its challenge, resolution before
    /// releasing a payment, and acknowledgement before returning success.
    /// On an uncertain storage error discard this handle and resume from the
    /// latest independently retained checkpoint pin.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_next_recorded<
        A: CallAuthenticator,
        F: FloorChecker,
        W: ServingWorker + ?Sized,
    >(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        worker: &mut W,
        challenge: SessionChallenge,
        history: &mut ControllerHistory,
        custody: &Word,
        mut save: impl FnMut(Vec<u8>, Word) -> Result<(), String>,
    ) -> Result<StepResult, String> {
        self.execute_next_inner(
            policy,
            worker,
            challenge,
            Some((history, custody, &mut save)),
        )
    }

    fn execute_next_inner<A: CallAuthenticator, F: FloorChecker, W: ServingWorker + ?Sized>(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        worker: &mut W,
        challenge: SessionChallenge,
        mut recording: Option<(
            &mut ControllerHistory,
            &Word,
            &mut dyn FnMut(Vec<u8>, Word) -> Result<(), String>,
        )>,
    ) -> Result<StepResult, String> {
        if self.recovery_required {
            return Err("resume purchase after uncertain checkpoint write".into());
        }
        let lease = self.lease.ok_or("purchase is not funded")?;
        let response = worker.authenticate_session(&challenge)?;
        let session = challenge.verify(&response, policy.portal.current_era())?;
        session.check_lease(
            lease,
            self.client.plan_digest(),
            policy.portal.current_era(),
        )?;
        // An interrupted response can resume on a new connection. Require
        // the same signed award before releasing even a pending nonce.
        if session.receipt_hold() != self.receipt_hold {
            return Err("signed replay reservation changed during purchase".into());
        }
        self.client.set_receipt(&session)?;
        if !self.client.awaiting_ack() {
            if self.client.tokens().len() >= self.request.steps as usize {
                return Err("purchase already complete".into());
            }
            let offer = match self.client.pending_offer() {
                Some(o) => o,
                None => worker.offer(policy.portal.current_era())?,
            };
            let nonce = match recording.as_mut() {
                Some((history, custody, save)) => {
                    self.client
                        .request_recorded(policy, offer, history, custody, &mut **save)?
                }
                None => self.client.request(policy, offer)?,
            };
            let response = worker.respond(nonce, policy.portal.current_era())?;
            match recording.as_mut() {
                Some((history, custody, save)) => {
                    self.client.fulfill_recorded(
                        policy,
                        response,
                        history,
                        custody,
                        &mut **save,
                    )?;
                }
                None => {
                    self.client.fulfill(policy, response)?;
                }
            }
        }
        self.client.reconcile_worker(worker)?;
        if let Some((history, custody, save)) = recording {
            self.recovery_required = true;
            let (bytes, pin) = self.client.checkpoint(policy, history, custody)?;
            save(bytes, pin)?;
            self.recovery_required = false;
        }
        let tick = self.client.acknowledged_ticks();
        let token = *self
            .client
            .tokens()
            .last()
            .ok_or("missing verified token")?;
        Ok(StepResult {
            token,
            tick,
            paid_total: u64::from(tick)
                .checked_mul(self.request.unit_price)
                .ok_or("payment overflow")?,
            done: tick >= self.request.steps,
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    mod observer {
        include!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../dreggference-sdk/tests/support/observer.rs"
        ));
    }
    fn request() -> PurchaseRequest {
        PurchaseRequest {
            prompt: vec![3, 4],
            temperature_q16: 65536,
            steps: 2,
            max_ticks: 5,
            unit_price: 3,
            budget: 15,
            expiry_slot: 200,
            scope: [1; 32],
            asset: [0; 32],
            worker: [2; 32],
            buyer: [3; 32],
        }
    }
    #[test]
    fn reservation_uses_capacity_and_rate() {
        let mut r = request();
        assert_eq!(r.reservation().unwrap(), 15);
        r.budget = 14;
        assert!(r.reservation().is_err());
        r.budget = u64::MAX;
        r.unit_price = u64::MAX;
        assert!(r.reservation().is_err());
        r.unit_price = 1;
        r.steps = 6;
        assert!(r.reservation().is_err());
        r.steps = 1;
        r.max_ticks = 1;
        assert_eq!(r.reservation().unwrap(), 1);
        r.prompt.clear();
        assert!(r.reservation().is_err());
    }
    #[test]
    #[ignore = "requires pinned registered model via DREGG_BONSAI_2B_GGUF"]
    fn rejected_binding_preserves_approved_purchase() {
        use crate::receipt_pq::ReceiptPqKey;
        use dreggference_sdk::provider_market::{
            Lease, Offer, Plan, Request, ReservationRequest, RESERVATION_DOMAIN,
        };
        let model = super::super::PaidModel::load(Path::new(
            &std::env::var_os("DREGG_BONSAI_2B_GGUF").expect("registered model path"),
        ))
        .unwrap();
        let verifier = model.verifier().unwrap();
        let directory = std::env::temp_dir().join(format!(
            "purchase-binding-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir(&directory).unwrap();
        let request = request();
        let mut purchase =
            Purchase::new(&verifier, &request, &directory.join("outbox"), &[9; 32]).unwrap();
        let approval = purchase.approval().unwrap();
        assert!(purchase.approval().unwrap() == approval);
        purchase.approve(&approval).unwrap();
        drop(purchase);
        let mut changed = request.clone();
        changed.unit_price += 1;
        changed.budget += u64::from(changed.max_ticks);
        assert!(Purchase::resume_approved(
            &verifier,
            &changed,
            &directory.join("outbox"),
            &[9; 32],
            &approval
        )
        .is_err());
        let mut purchase = Purchase::resume_approved(
            &verifier,
            &request,
            &directory.join("outbox"),
            &[9; 32],
            &approval,
        )
        .unwrap();
        assert!(purchase.approval().unwrap() == approval);
        let terms = *purchase.terms();
        let admit = |asset| {
            LiveLease::admit_confirmed(
                request.scope,
                asset,
                2,
                terms,
                [8; 32],
                [7; 24],
                |_, _, _| Ok(20),
            )
            .unwrap()
            .0
        };
        let live = admit(request.asset);
        let wrong_asset = admit([6; 32]);
        let key = ReceiptPqKey::from_xi(&[81; 32]);
        let session = |lease: &LiveLease| {
            let request = Request {
                id: [10; 32],
                model_plan: purchase.plan_digest(),
                policy: [12; 32],
                scope: lease.scope,
                asset: lease.asset,
                buyer: terms.payer_refund_owner_root,
                deadline: terms.expiry_slot,
            };
            let offer = Offer {
                request,
                payee: terms.payee_owner_root,
                unit_price: terms.unit_price,
                capacity: u32::try_from(terms.max_ticks).unwrap(),
                ready_at: 18,
                slots_per_tick: 1,
            }
            .sign(crate::service_offer::fixture_standing(), *key.pk(), |m, c| key.sign_message(m, c))
            .unwrap();
            let plan = Plan {
                request,
                leases: vec![Lease {
                    key_hash: key.pk_hash(),
                    payee: terms.payee_owner_root,
                    ticks: u32::try_from(terms.max_ticks).unwrap(),
                    unit_price: terms.unit_price,
                    reserved: approval.amount,
                    finish_by: 25,
                }],
                reserved: approval.amount,
                switches: 0,
            };
            let reservation = ReservationRequest {
                plan,
                index: 0,
                operator: key.pk_hash(),
                offer,
                terms,
                leaf: lease.leaf,
                activate_before: 21,
            };
            let held = reservation
                .plan
                .reservation_digest(0, &reservation.reservation(), 19)
                .unwrap();
            let acceptance = key.sign_message(&held, RESERVATION_DOMAIN).unwrap();
            let challenge =
                SessionChallenge::for_lease(&reservation, &acceptance, lease, 19, 20, [1; 32])
                    .unwrap();
            let response = challenge.answer(&key).unwrap();
            challenge.verify(&response, 20).unwrap()
        };
        let wrong_session = session(&wrong_asset);
        let valid_session = session(&live);
        assert!(purchase.bind(&wrong_asset, &wrong_session, 20).is_err());
        purchase.bind(&live, &valid_session, 20).unwrap();
        assert!(purchase.tokens().is_empty());
        let frontier = purchase.into_frontier().unwrap();
        use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
        let mut lair = observer::observer(20);
        let mut registry = MembraneRegistry::new();
        registry.create_membrane(1, lair.lair_id, [4; 50]).unwrap();
        let mut portal = AnchorPortalHost::new([5; 32], 20, 6, false).unwrap();
        let mut policy = InferencePolicy {
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: [4; 50],
            publication: None,
        };
        let mut changed = request.clone();
        changed.asset = [42; 32];
        assert!(Purchase::resume(
            &verifier,
            &changed,
            &live,
            &directory.join("outbox"),
            &[9; 32],
            &policy,
            &frontier,
            &valid_session
        )
        .is_err());
        // A valid signature for a different lease is insufficient. Recovery
        // must release the outbox lock and retain the frontier for retry.
        assert!(Purchase::resume(
            &verifier,
            &request,
            &live,
            &directory.join("outbox"),
            &[9; 32],
            &policy,
            &frontier,
            &wrong_session,
        )
        .is_err());
        let resumed = Purchase::resume(
            &verifier,
            &request,
            &live,
            &directory.join("outbox"),
            &[9; 32],
            &policy,
            &frontier,
            &valid_session,
        )
        .unwrap();
        assert_eq!(resumed.terms(), &terms);
        assert!(resumed.tokens().is_empty());
        let mut history = ControllerHistory::new(&policy, request.scope, terms).unwrap();
        let (record, pin) = resumed.checkpoint(&policy, &mut history, &[9; 32]).unwrap();
        drop(resumed);
        assert!(Purchase::resume_recorded(
            &verifier,
            &request,
            &live,
            &directory.join("outbox"),
            &[9; 32],
            &mut policy,
            &record,
            [0; 32],
            &valid_session
        )
        .is_err());
        assert!(Purchase::resume_recorded(
            &verifier,
            &request,
            &live,
            &directory.join("outbox"),
            &[9; 32],
            &mut policy,
            &record,
            pin,
            &wrong_session
        )
        .is_err());
        let (restored, restored_history) = Purchase::resume_recorded(
            &verifier,
            &request,
            &live,
            &directory.join("outbox"),
            &[9; 32],
            &mut policy,
            &record,
            pin,
            &valid_session,
        )
        .unwrap();
        assert_eq!(restored.acknowledged_ticks(), 0);
        assert_eq!(restored_history.len(), 0);
        assert_eq!(restored.terms(), &terms);
        drop(restored);
        std::fs::remove_dir_all(directory).unwrap();
    }
}
