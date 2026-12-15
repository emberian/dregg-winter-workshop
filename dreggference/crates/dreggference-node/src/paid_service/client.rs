//! Buyer-controlled approval and whole-pass replay. The trusted controller
//! retains the frontier independently of the payer's local token journal.
mod heartbeat;
use super::{config, hex, LiveLease, ServiceStatus, REGISTERED};
use crate::bonsai_engine::{
    meter::{InferenceCall, InferenceMeter, InferencePolicy, VrfServerCommitment},
    StapledReplayModel,
};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms, tab_voucher::TabTickFrame};
use heartbeat::Heartbeat;
use panzk_zkvm::{
    anchor_powercall::PowercallStatus,
    bushel_host::{CallAuthenticator, FloorChecker},
};
use std::{fmt, path::Path, sync::Arc};

type Word = [u8; 32];

/// Display locally for operator consent. Never publish this on the status channel.
#[derive(Clone, PartialEq, Eq)]
pub struct FundingSummary {
    pub scope: Word,
    pub asset: Word,
    pub terms: Pool5PayWordChannelTerms,
    pub amount: u64,
    pub model: Word,
    pub nonce: Word,
}

impl fmt::Display for FundingSummary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let t = &self.terms;
        write!(f,"Ternary-Bonsai-2-2B {} | reserve {} of {} in {} | {} tokens at {} each | worker {} | refund {} | expiry slot {} | lease {} | approval {}",
            hex(&self.model),self.amount,hex(&self.asset),hex(&self.scope),
            t.max_ticks,t.unit_price,hex(&t.payee_owner_root),hex(&t.payer_refund_owner_root),
            t.expiry_slot,hex(&t.app_tag()),hex(&self.nonce))
    }
}

enum Funding {
    Draft,
    Reviewing(FundingSummary),
    Approved(FundingSummary),
    Bound(Word),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct PolicyPin {
    kernel: Word,
    lair: u64,
    membrane: u64,
    book: [u8; 50],
}

#[derive(Clone)]
struct Outstanding {
    offer: VrfServerCommitment,
    call: Arc<InferenceCall>,
    request: [u8; 48],
}

/// A historical handle alone cannot detect a rolled-back journal. Retain
/// the latest controller frontier after admission and after acceptance.
#[derive(Clone)]
pub struct ClientFrontier {
    scope: Word,
    terms: Pool5PayWordChannelTerms,
    leaf: Word,
    policy: Option<PolicyPin>,
    last: Option<Arc<InferenceCall>>,
    pending: Option<Outstanding>,
}

pub struct PaidClient<'a> {
    heartbeat: Option<Heartbeat>,
    meter: InferenceMeter<'a>,
    scope: Word,
    funding: Funding,
    failed: bool,
    policy: Option<PolicyPin>,
    last: Option<Arc<InferenceCall>>,
    pending: Option<Outstanding>,
}

fn check_model(model: &StapledReplayModel<'_>) -> Result<(), String> {
    if model.model_commitment() != REGISTERED || model.projection_count() != 97 {
        return Err("unexpected model commitment or projection count".into());
    }
    Ok(())
}

impl<'a> PaidClient<'a> {
    /// Creates an unfunded outbox. No service can begin until bind succeeds.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        model: &'a super::PaidVerifier<'a>,
        prompt: &[u32],
        temp: u32,
        scope: Word,
        cap: u32,
        unit_price: u64,
        expiry: u64,
        payee: Word,
        payer: Word,
        outbox: &Path,
        custody: &Word,
    ) -> Result<Self, String> {
        let model = &model.0;
        check_model(model)?;
        let meter = InferenceMeter::new(
            model,
            &config(),
            prompt,
            temp,
            scope,
            cap,
            unit_price,
            expiry,
            payee,
            payer,
            outbox,
            custody,
        )
        .map_err(|e| e.to_string())?;
        let mut client = Self {
            heartbeat: None,
            meter,
            scope,
            failed: false,
            funding: Funding::Draft,
            policy: None,
            last: None,
            pending: None,
        };
        client.heartbeat = Heartbeat::configured(outbox, client.status(0), expiry);
        Ok(client)
    }

    fn publish(&self, observed_slot: Option<u64>) {
        if let Some(beat) = &self.heartbeat {
            beat.update(self.status(observed_slot.unwrap_or(0)), observed_slot);
        }
    }

    pub fn terms(&self) -> &Pool5PayWordChannelTerms {
        self.meter.terms()
    }
    pub fn plan_digest(&self) -> Word {
        self.meter.plan_digest()
    }
    pub fn tokens(&self) -> &[u32] {
        self.meter.tokens()
    }

    /// A new review invalidates any previously displayed challenge.
    pub fn approval_summary(&mut self, asset: Word) -> Result<FundingSummary, String> {
        if !matches!(self.funding, Funding::Draft | Funding::Reviewing(_)) {
            return Err("reservation already approved".into());
        }
        let terms = *self.terms();
        let summary = FundingSummary {
            scope: self.scope,
            asset,
            terms,
            model: REGISTERED,
            amount: terms
                .max_ticks
                .checked_mul(terms.unit_price)
                .ok_or("amount overflow")?,
            nonce: dreggference_sdk::dreggfi_router::draw_os_bytes()
                .map_err(|_| "approval entropy unavailable")?,
        };
        self.funding = Funding::Reviewing(summary.clone());
        self.publish(None);
        Ok(summary)
    }

    /// Native wallet consent must come from a terminal. Piped input and
    /// redirected diagnostics cannot authorize a reservation.
    pub fn approve_terminal(&mut self, asset: Word) -> Result<FundingSummary, String> {
        use std::io::{self, IsTerminal, Write};
        let input = io::stdin();
        let mut output = io::stderr();
        if !input.is_terminal() || !output.is_terminal() {
            return Err("interactive terminal required for inference approval".into());
        }
        let summary = self.approval_summary(asset)?;
        let intent = format!("FUND {} {}", summary.amount, hex(&summary.nonce[..8]));
        writeln!(
            output,
            "{summary}\nType {intent} to approve this reservation. Anything else cancels."
        )
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())?;
        let mut answer = String::new();
        input.read_line(&mut answer).map_err(|e| e.to_string())?;
        if answer
            .strip_suffix('\n')
            .map(|s| s.strip_suffix('\r').unwrap_or(s))
            != Some(intent.as_str())
        {
            self.funding = Funding::Draft;
            return Err("inference reservation cancelled".into());
        }
        self.approve(&summary)?;
        Ok(summary)
    }

    pub fn approve(&mut self, grant: &FundingSummary) -> Result<(), String> {
        if !matches!(&self.funding,Funding::Reviewing(summary) if summary==grant) {
            return Err("missing, stale or modified approval".into());
        }
        self.funding = Funding::Approved(grant.clone());
        self.publish(None);
        Ok(())
    }

    pub fn bind(&mut self, lease: &LiveLease) -> Result<(), String> {
        let Funding::Approved(summary) = &self.funding else {
            return Err("approval required before binding".into());
        };
        if lease.terms != summary.terms
            || lease.scope != self.scope
            || lease.asset != summary.asset
            || lease
                .terms
                .channel_note(lease.asset, summary.amount, &lease.secret, lease.salt)
                .commitment()
                != lease.leaf
        {
            return Err("funded lease differs from approved reservation".into());
        }
        self.funding = Funding::Bound(lease.leaf);
        self.publish(Some(lease.observed_slot));
        Ok(())
    }

    fn check_policy<A: CallAuthenticator, F: FloorChecker>(
        &self,
        policy: &InferencePolicy<'_, A, F>,
    ) -> Result<PolicyPin, String> {
        if self.failed {
            return Err("reopen the failed inference client".into());
        }
        if !matches!(self.funding, Funding::Bound(_))
            || policy.portal.current_era() >= self.terms().expiry_slot
        {
            return Err("lease not funded or expired".into());
        }
        let pin = PolicyPin {
            kernel: policy.portal.vk_kernel(),
            lair: policy.lair.lair_id,
            membrane: policy.membrane,
            book: policy.constraint_book,
        };
        if self.policy.is_some_and(|expected| expected != pin)
            || !policy.registry.get(pin.membrane).is_some_and(|m| {
                !m.revoked && m.controller_vat == pin.lair && m.policy_digest == pin.book
            })
        {
            return Err("inference policy changed or revoked".into());
        }
        if let Some(pending) = &self.pending {
            let id = pending.call.id();
            let portal = policy
                .portal
                .async_powercall(id)
                .ok_or("missing inference request")?;
            let soon = policy
                .lair
                .soons
                .get(id)
                .ok_or("missing inference callback")?;
            if pending.request != portal.request_port_commit48
                || soon.membrane_stack != [pin.membrane]
                || soon.header.constraint_book_vk != pin.book
                || soon.is_broken()
                || !(portal.status == PowercallStatus::Pending
                    || policy.checkpoint(&pending.call).is_ok())
            {
                return Err("stale inference callback".into());
            }
        }
        Ok(pin)
    }

    pub fn request<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        offer: VrfServerCommitment,
    ) -> Result<Word, String> {
        self.publish(Some(policy.portal.current_era()));
        let pin = self.check_policy(policy)?;
        if let Some(pending) = &self.pending {
            if pending.offer != offer {
                return Err("different offer while awaiting response".into());
            }
            return Ok(pending.call.nonce());
        }
        self.failed = true;
        let call = policy.request(&mut self.meter, offer).map_err(|e| {
            self.publish(None);
            e.to_string()
        })?;
        let request = policy
            .portal
            .async_powercall(call.id())
            .ok_or("missing admitted request")?
            .request_port_commit48;
        self.policy = Some(pin);
        let nonce = call.nonce();
        self.pending = Some(Outstanding {
            offer,
            call: Arc::new(call),
            request,
        });
        self.failed = false;
        self.publish(Some(policy.portal.current_era()));
        Ok(nonce)
    }

    pub fn fulfill<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        policy: &mut InferencePolicy<'_, A, F>,
        response: Vec<u8>,
    ) -> Result<(u32, TabTickFrame), String> {
        self.check_policy(policy)?;
        let pending = self
            .pending
            .as_ref()
            .ok_or("no outstanding inference request")?;
        self.failed = true;
        let result = policy
            .fulfill(&mut self.meter, &pending.call, response)
            .map_err(|e| {
                self.publish(None);
                e.to_string()
            })?;
        self.last = self.pending.take().map(|p| p.call);
        self.failed = false;
        self.publish(Some(policy.portal.current_era()));
        Ok(result)
    }

    pub fn recover_payment(&self, response: &[u8]) -> Result<(u32, TabTickFrame), String> {
        self.meter.last_payment(response).map_err(|e| e.to_string())
    }

    pub fn frontier(&self) -> Result<ClientFrontier, String> {
        let Funding::Bound(leaf) = self.funding else {
            return Err("lease not funded".into());
        };
        Ok(ClientFrontier {
            scope: self.scope,
            terms: *self.terms(),
            leaf,
            policy: self.policy,
            last: self.last.clone(),
            pending: self.pending.clone(),
        })
    }

    pub fn into_frontier(self) -> Result<ClientFrontier, String> {
        self.frontier()
    }

    /// If the controller committed before an interrupted payment write,
    /// replay the exact pending response through fulfill to complete it.
    #[allow(clippy::too_many_arguments)]
    pub fn resume<A: CallAuthenticator, F: FloorChecker>(
        model: &'a super::PaidVerifier<'a>,
        prompt: &[u32],
        temp: u32,
        lease: &LiveLease,
        outbox: &Path,
        custody: &Word,
        policy: &InferencePolicy<'_, A, F>,
        mut frontier: ClientFrontier,
    ) -> Result<Self, String> {
        let model = &model.0;
        check_model(model)?;
        if frontier.scope != lease.scope
            || frontier.terms != lease.terms
            || frontier.leaf != lease.leaf
        {
            return Err("different lease on resume".into());
        }
        let prior = match &frontier.last {
            Some(call) => policy.checkpoint(call).map_err(|e| e.to_string())?,
            None => (0, [0; 32]),
        };
        let reopen = |(tick, digest), pending| {
            InferenceMeter::resume(
                model,
                &config(),
                prompt,
                temp,
                lease.scope,
                lease.terms,
                outbox,
                custody,
                tick,
                digest,
                pending,
            )
            .map_err(|e| e.to_string())
        };
        let meter = match &frontier.pending {
            None => reopen(prior, None)?,
            Some(pending) => match reopen(prior, Some(pending.call.nonce())) {
                Ok(meter) => meter,
                Err(_) => {
                    // A successful payment may already be durable even when
                    // its return packet never reached the caller.
                    let confirmed = policy
                        .checkpoint(&pending.call)
                        .map_err(|e| e.to_string())?;
                    let meter = reopen(confirmed, None)?;
                    frontier.last = frontier.pending.take().map(|p| p.call);
                    meter
                }
            },
        };
        let mut client = Self {
            heartbeat: None,
            meter,
            scope: lease.scope,
            failed: false,
            funding: Funding::Bound(lease.leaf),
            policy: frontier.policy,
            last: frontier.last,
            pending: frontier.pending,
        };
        client.check_policy(policy)?;
        let slot = lease.observed_slot.max(policy.portal.current_era());
        client.heartbeat =
            Heartbeat::configured(outbox, client.status(slot), lease.terms.expiry_slot);
        client.publish(Some(slot));
        Ok(client)
    }

    pub fn status(&self, current_slot: u64) -> ServiceStatus {
        let ticks = self.meter.released();
        let expired = current_slot >= self.terms().expiry_slot;
        let exhausted = u64::from(ticks) == self.terms().max_ticks;
        let phase = if expired {
            "expired"
        } else if exhausted {
            "exhausted"
        } else if self.failed {
            "error"
        } else if self.pending.is_some() {
            "proving"
        } else {
            match self.funding {
                Funding::Draft | Funding::Reviewing(_) => "approval",
                Funding::Approved(_) => "funding",
                Funding::Bound(_) => "ready",
            }
        };
        ServiceStatus {
            ready: phase == "ready",
            verified_ticks: ticks,
            phase,
            max_ticks: self.terms().max_ticks,
        }
    }
}
