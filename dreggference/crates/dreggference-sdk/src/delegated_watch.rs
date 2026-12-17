//! Controller-side authorization for one watch. Supply an authoritative host,
//! pool and clocks. Persist the updated watch before an external attempt.
//! Keep the latest checkpoint pin independently of the sealed bytes. No signing authority travels.
use crate::{
    dreggfi_router::{ChainShieldedPool, WalletPublicDescriptor},
    service_watch::{PayerEvidence, ServiceWatch, SettlementStatus, WatchAction},
};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms, receipt::sha256};
use panzk_passkey::prf_custody::{FaceIdPrfCustody, NoteDiscoveryEnvelope};
use panzk_zkvm::bushel_host::{
    cap_digest, AuthCtx, BushelHost, CallAuthenticator, Digest50, FloorChecker, HostId,
    PrincipalId, Target,
};
pub const OBSERVE: u32 = 0;
pub const REQUEST_COLLECTION: u32 = 1;

/// Bind a fresh object to each lease. Independently authenticate the holder's recipient key.
#[derive(Clone, Copy)]
pub struct WatchAuthority {
    pub host_id: HostId,
    pub owner: PrincipalId,
    pub holder: PrincipalId,
    pub slot: u32,
    pub target: Target,
}
#[derive(Clone, Copy)]
pub struct WatchTime {
    pub grant_era: u64,
    pub pool_slot: u64,
}

impl WatchAuthority {
    fn permission<A: CallAuthenticator, F: FloorChecker>(
        &self,
        host: &BushelHost<A, F>,
        op: u32,
        now: WatchTime,
    ) -> Result<Digest50, String> {
        if host.host_id() != &self.host_id {
            return Err("different watch host".into());
        }
        let slot = host
            .caps()
            .slot(self.holder, self.slot)
            .filter(|c| c.grant.holder == self.holder)
            .ok_or("watch operation not delegated")?;
        // Authmesh decides whether the holder's grant does `op` on the target
        // for the owner at the grant era, with no discharge presented.
        let acts_for = AuthCtx::of_grant(slot.grant.clone(), self.target, now.grant_era)
            .map(|ctx| ctx.acts_for(op));
        if acts_for != Some(self.owner) {
            return Err("wrong watch grant, expired or undischarged".into());
        }
        Ok(cap_digest(slot))
    }
    /// Sign only after resuming the exact encrypted observation under a trusted
    /// pin and checking the proposed collection locally.
    pub fn collection_message(&self, cap: &Digest50, pin: &[u8; 32]) -> [u8; 32] {
        sha256(&[
            b"DRGWCH01/request-collection/v1",
            &self.host_id,
            &self.owner.to_le_bytes(),
            &self.holder.to_le_bytes(),
            &self.slot.to_le_bytes(),
            &self.target.0.to_le_bytes(),
            &self.target.1.to_le_bytes(),
            cap,
            pin,
        ])
    }
}
pub struct WatchObservation {
    pub encrypted: Vec<u8>,
    pub pin: [u8; 32],
    pub capability: Digest50,
}
/// Local limits for delegating one collection. The signed observation
/// already commits to the exact ticks and the lease's immutable unit price.
#[derive(Clone, Copy)]
pub struct CollectionLimits {
    pub max_earnings: u64,
    /// Inclusive. The underlying watch also checks the service expiry slot.
    pub last_pool_slot: u64,
}

/// The exact request handed to the settler. A request ID identifies the
/// signed observation locally, never a receipt of host consumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CollectionAttempt {
    pub request_id: [u8; 32],
    pub ticks: u32,
    pub amount: u64,
    pub grant_era: u64,
    pub pool_slot: u64,
}

/// Private controller view. Keep scheduling history separate from observed
/// host effects. Cancellation only withdraws an unanswered recommendation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CollectionProgress {
    pub verified_ticks: u32,
    pub pending: Option<[u8; 32]>,
    pub last_cancelled: Option<[u8; 32]>,
    pub last_attempt: Option<CollectionAttempt>,
    pub settlement: SettlementStatus,
}

impl CollectionProgress {
    /// True if the winning payout matches the last request. This does not
    /// attribute that spend to a specific sponsor, transaction or relay.
    pub fn payout_matches_attempt(&self) -> Option<bool> {
        let attempt = self.last_attempt?;
        let SettlementStatus::Applied { ticks, paid, .. } = self.settlement else {
            return None;
        };
        Some(ticks == u64::from(attempt.ticks) && paid == attempt.amount)
    }
}

struct Pending {
    issued_era: u64,
    last_pool_slot: u64,
    cap: Digest50,
    pin: [u8; 32],
    action: WatchAction,
}
pub struct DelegatedWatch {
    authority: WatchAuthority,
    recipient: WalletPublicDescriptor,
    watch: ServiceWatch,
    pending: Option<Pending>,
    last_attempt: Option<CollectionAttempt>,
    last_cancelled: Option<[u8; 32]>,
}
impl DelegatedWatch {
    pub fn new(
        watch: ServiceWatch,
        authority: WatchAuthority,
        recipient: WalletPublicDescriptor,
    ) -> Result<Self, String> {
        recipient
            .verify()
            .map_err(|_| "invalid watcher descriptor")?;
        Ok(Self {
            watch,
            authority,
            recipient,
            pending: None,
            last_attempt: None,
            last_cancelled: None,
        })
    }
    pub fn accept(&mut self, frame: &[u8]) -> Result<(), String> {
        self.watch.accept(frame)
    }
    pub fn into_watch(self) -> ServiceWatch {
        self.watch
    }
    pub fn plan(&mut self, pool: &ChainShieldedPool, slot: u64) -> Result<WatchAction, String> {
        self.watch.plan(pool, slot)
    }
    /// The controller can still inspect the result after revocation or
    /// expiry. Never expose this method directly to a former delegate.
    /// The authenticated pool and optional payer evidence are independent
    /// of the actor whose acknowledgement may have gone missing.
    pub fn progress<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        host: &BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
        payer: Option<PayerEvidence<'_>>,
    ) -> Result<CollectionProgress, String> {
        if host.host_id() != &self.authority.host_id {
            return Err("different watch host".into());
        }
        let settlement = self.watch.settlement_status(pool, now.pool_slot, payer)?;
        let pending = if let Some(p) = &self.pending {
            if now.grant_era >= p.issued_era
                && now.pool_slot <= p.last_pool_slot
                && self
                    .authority
                    .permission(host, REQUEST_COLLECTION, now)
                    .ok()
                    == Some(p.cap)
                && self.watch.plan(pool, now.pool_slot)? == p.action
            {
                Some(p.pin)
            } else {
                None
            }
        } else {
            None
        };
        Ok(CollectionProgress {
            verified_ticks: self.watch.verified_ticks(),
            pending,
            last_attempt: self.last_attempt,
            last_cancelled: self.last_cancelled,
            settlement,
        })
    }

    /// Cancel only the request the caller observed. A later handoff,
    /// submitted attempt or already earned payment is never cancelled.
    /// Checkpoint before reporting a durable cancellation to the caller.
    pub fn cancel_pending(&mut self, pin: [u8; 32]) -> Result<(), String> {
        if self.pending.as_ref().map(|p| p.pin) != Some(pin) {
            return Err("not the current pending watch".into());
        }
        self.pending = None;
        self.last_cancelled = Some(pin);
        Ok(())
    }

    /// Publish the encrypted observation and its independent pin. Return
    /// success from the callback only after durable handoff. A failed send
    /// leaves the previous reply eligible, subject to live checks below.
    pub fn observe<A: CallAuthenticator, F: FloorChecker, T>(
        &mut self,
        host: &BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
        publish: impl FnOnce(&WatchObservation) -> Result<T, String>,
    ) -> Result<T, String> {
        self.stage(host, pool, now, None, |observation, _| publish(observation))
    }

    /// Commit the controller checkpoint, its protected latest pin and the
    /// outgoing encrypted observation in one local transaction. Dispatch from
    /// the committed outbox only. The delegate never receives the checkpoint.
    /// A storage error keeps the previous request in force. The supplied
    /// storage adapter must resolve an ambiguous commit before retrying.
    #[allow(clippy::too_many_arguments)]
    pub fn observe_durable<A: CallAuthenticator, F: FloorChecker, T>(
        &mut self,
        host: &BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
        limits: CollectionLimits,
        controller: &WalletPublicDescriptor,
        commit: impl FnOnce(&WatchObservation, Vec<u8>, [u8; 32]) -> Result<T, String>,
    ) -> Result<T, String> {
        controller
            .verify()
            .map_err(|_| "invalid controller descriptor")?;
        self.stage(host, pool, now, Some(limits), |obs, candidate| {
            let (bytes, head) = candidate.checkpoint(controller)?;
            commit(obs, bytes, head)
        })
    }

    fn stage<A: CallAuthenticator, F: FloorChecker, T>(
        &mut self,
        host: &BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
        limits: Option<CollectionLimits>,
        publish: impl FnOnce(&WatchObservation, &Self) -> Result<T, String>,
    ) -> Result<T, String> {
        let cap = self.authority.permission(host, OBSERVE, now)?;
        if self
            .pending
            .as_ref()
            .is_some_and(|p| p.issued_era > now.grant_era)
        {
            return Err("watch grant clock regressed".into());
        }
        let action = self.watch.plan(pool, now.pool_slot)?;
        if let Some(limit) = limits {
            self.authority.permission(host, REQUEST_COLLECTION, now)?;
            if now.pool_slot > limit.last_pool_slot
                || !matches!(action,WatchAction::Collect{amount,..} if amount<=limit.max_earnings)
            {
                return Err("collection outside delegated limits".into());
            }
        }
        let (encrypted, pin) = self.watch.seal_for(&self.recipient)?;
        let next = matches!(action, WatchAction::Collect { .. }).then_some(Pending {
            cap,
            pin,
            action,
            issued_era: now.grant_era,
            last_pool_slot: limits.map_or(u64::MAX, |l| l.last_pool_slot),
        });
        let previous = std::mem::replace(&mut self.pending, next);
        let result = publish(
            &WatchObservation {
                encrypted,
                pin,
                capability: cap,
            },
            self,
        );
        if result.is_err() {
            self.pending = previous;
        }
        result
    }

    fn checkpoint_pin(
        authority: &WatchAuthority,
        recipient: &WalletPublicDescriptor,
        bytes: &[u8],
    ) -> [u8; 32] {
        let context = authority.collection_message(&[0; 50], &recipient.dir_id);
        sha256(&[
            b"DRGWCH01/controller/v3",
            &context,
            &recipient.owner_root,
            bytes,
        ])
    }

    /// Private checkpoint for the controller's own recovery key. Persist
    /// bytes (including private progress metadata) and advance the independently protected pin before dispatching
    /// an external attempt. Neither value goes in the delegate's ticket.
    pub fn checkpoint(
        &self,
        controller: &WalletPublicDescriptor,
    ) -> Result<(Vec<u8>, [u8; 32]), String> {
        let (mut bytes, pin) = self.watch.seal_for(controller)?;
        bytes.extend(pin);
        let flags =
            u8::from(self.last_attempt.is_some()) | (u8::from(self.last_cancelled.is_some()) << 1);
        bytes.push(flags);
        if let Some(a) = self.last_attempt {
            bytes.extend(a.request_id);
            bytes.extend(a.ticks.to_le_bytes());
            bytes.extend(a.grant_era.to_le_bytes());
            bytes.extend(a.pool_slot.to_le_bytes());
        }
        if let Some(pin) = self.last_cancelled {
            bytes.extend(pin);
        }
        if let Some(Pending {
            cap,
            pin,
            action: WatchAction::Collect { ticks, amount },
            issued_era,
            last_pool_slot,
        }) = &self.pending
        {
            bytes.extend_from_slice(cap);
            bytes.extend_from_slice(pin);
            bytes.extend(ticks.to_le_bytes());
            bytes.extend(amount.to_le_bytes());
            bytes.extend(issued_era.to_le_bytes());
            bytes.extend(last_pool_slot.to_le_bytes());
        }
        let head = Self::checkpoint_pin(&self.authority, &self.recipient, &bytes);
        Ok((bytes, head))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn restore(
        pool: &ChainShieldedPool,
        slot: u64,
        terms: Pool5PayWordChannelTerms,
        controller: &FaceIdPrfCustody,
        authority: WatchAuthority,
        recipient: WalletPublicDescriptor,
        bytes: &[u8],
        latest: [u8; 32],
    ) -> Result<Self, String> {
        const W: usize = NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES;
        const BASE: usize = W + 32;
        const ATTEMPT: usize = 32 + 4 + 8 + 8;
        const REQUEST: usize = 50 + 32 + 4 + 8 + 8 + 8;
        let flags = *bytes.get(BASE).ok_or("short watch checkpoint")?;
        let offset =
            BASE + 1 + usize::from(flags & 1) * ATTEMPT + usize::from((flags >> 1) & 1) * 32;
        if flags > 3
            || (bytes.len() != offset && bytes.len() != offset + REQUEST)
            || Self::checkpoint_pin(&authority, &recipient, bytes) != latest
        {
            return Err("wrong watch checkpoint or authority".into());
        }
        let watch = ServiceWatch::resume(
            pool,
            slot,
            terms,
            controller,
            &bytes[..W],
            bytes[W..BASE].try_into().unwrap(),
        )?;
        let mut c = Self::new(watch, authority, recipient)?;
        if flags & 1 != 0 {
            let record = &bytes[BASE + 1..BASE + 1 + ATTEMPT];
            let ticks = u32::from_le_bytes(record[32..36].try_into().unwrap());
            let pool_slot = u64::from_le_bytes(record[44..52].try_into().unwrap());
            if ticks == 0
                || ticks > c.watch.verified_ticks()
                || pool_slot > slot
                || pool_slot >= terms.expiry_slot
            {
                return Err("inconsistent watch attempt".into());
            }
            c.last_attempt = Some(CollectionAttempt {
                request_id: record[..32].try_into().unwrap(),
                ticks,
                amount: u64::from(ticks)
                    .checked_mul(terms.unit_price)
                    .ok_or("bad watch amount")?,
                grant_era: u64::from_le_bytes(record[36..44].try_into().unwrap()),
                pool_slot,
            });
        }
        if flags & 2 != 0 {
            c.last_cancelled = Some(bytes[offset - 32..offset].try_into().unwrap());
        }
        let tail = &bytes[offset..];
        if !tail.is_empty() {
            let ticks = u32::from_le_bytes(tail[82..86].try_into().unwrap());
            let amount = u64::from_le_bytes(tail[86..94].try_into().unwrap());
            let last_pool_slot = u64::from_le_bytes(tail[102..110].try_into().unwrap());
            if slot > last_pool_slot
                || c.watch.plan(pool, slot)? != (WatchAction::Collect { ticks, amount })
            {
                // A newer claim or closed lease supersedes only the outstanding
                // request. The authenticated watch itself remains recoverable.
                return Ok(c);
            }
            c.pending = Some(Pending {
                issued_era: u64::from_le_bytes(tail[94..102].try_into().unwrap()),
                last_pool_slot,
                cap: tail[..50].try_into().unwrap(),
                pin: tail[50..82].try_into().unwrap(),
                action: WatchAction::Collect { ticks, amount },
            });
        }
        Ok(c)
    }

    /// Recheck authority and the amount before reserving a single attempt.
    /// Does not broadcast, sign, or authorize a refund.
    pub fn schedule<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        host: &mut BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
        tag: &[u8],
    ) -> Result<WatchAction, String> {
        let pending = self
            .pending
            .as_ref()
            .ok_or("no outstanding watch request")?;
        if now.grant_era < pending.issued_era || now.pool_slot > pending.last_pool_slot {
            return Err("watch reply outside its validity window".into());
        }
        let cap = self.authority.permission(host, REQUEST_COLLECTION, now)?;
        let approved = self.authority.collection_message(&cap, &pending.pin);
        if cap != pending.cap
            || !host
                .authenticator_mut()
                .verify(self.authority.holder, &approved, tag)
        {
            return Err("stale or unauthorized watch reply".into());
        }
        if !matches!(pending.action, WatchAction::Collect { .. })
            || self.watch.plan(pool, now.pool_slot)? != pending.action
        {
            return Err("collection no longer matches observation".into());
        }
        let WatchAction::Collect { ticks, amount } = pending.action else {
            return Err("no collection".into());
        };
        let action = self.watch.submit(pool, now.pool_slot)?;
        self.last_attempt = Some(CollectionAttempt {
            request_id: approved,
            ticks,
            amount,
            grant_era: now.grant_era,
            pool_slot: now.pool_slot,
        });
        self.pending = None;
        Ok(action)
    }

    /// Persist the exact request ID and submitted cursor before returning
    /// work to the external settler. On failure reopen from the protected
    /// latest pin. Resolve ambiguous writes in the store before retrying.
    pub fn schedule_durable<A: CallAuthenticator, F: FloorChecker>(
        mut self,
        host: &mut BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
        tag: &[u8],
        controller: &WalletPublicDescriptor,
        commit: impl FnOnce(CollectionAttempt, Vec<u8>, [u8; 32]) -> Result<(), String>,
    ) -> Result<(Self, CollectionAttempt), String> {
        controller
            .verify()
            .map_err(|_| "invalid controller descriptor")?;
        self.schedule(host, pool, now, tag)?;
        let attempt = self.last_attempt.ok_or("missing watch attempt")?;
        let (bytes, head) = self.checkpoint(controller)?;
        commit(attempt, bytes, head)?;
        Ok((self, attempt))
    }
}
