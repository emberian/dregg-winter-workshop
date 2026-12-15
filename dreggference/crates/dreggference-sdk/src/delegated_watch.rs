//! Controller-side authorization for one watch. Supply an authoritative host,
//! pool and clocks. Persist the updated watch before an external attempt.
//! Keep the latest checkpoint pin independently of the sealed bytes. No signing authority travels.
use crate::{
    dreggfi_router::{ChainShieldedPool, WalletPublicDescriptor},
    service_watch::{ServiceWatch, WatchAction},
};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms, receipt::sha256};
use panzk_passkey::prf_custody::{FaceIdPrfCustody, NoteDiscoveryEnvelope};
use panzk_zkvm::bushel_host::{
    cap_digest, BushelHost, CallAuthenticator, Digest50, FloorChecker, GrantScope, HostId,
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
        let caps = host.caps();
        let grant = caps
            .invoke_via_slot(self.holder, self.slot, self.target, op)
            .map_err(|_| "watch operation not delegated")?;
        if grant.root != self.owner
            || grant.scope != GrantScope::Object(self.target.0, self.target.1)
            || now.grant_era > grant.expiry_era
            || !grant.caveats.is_empty()
        {
            return Err("wrong watch grant, expired or undischarged".into());
        }
        Ok(cap_digest(
            caps.slot(self.holder, self.slot).ok_or("missing slot")?,
        ))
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
            b"DRGWCH01/controller/v2",
            &context,
            &recipient.owner_root,
            bytes,
        ])
    }

    /// Private checkpoint for the controller's own recovery key. Persist
    /// bytes and advance the independently protected pin before dispatching
    /// an external attempt. Neither value goes in the delegate's ticket.
    pub fn checkpoint(
        &self,
        controller: &WalletPublicDescriptor,
    ) -> Result<(Vec<u8>, [u8; 32]), String> {
        let (mut bytes, pin) = self.watch.seal_for(controller)?;
        bytes.extend(pin);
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
        if (bytes.len() != BASE && bytes.len() != BASE + 110)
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
        let tail = &bytes[BASE..];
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
        let action = self.watch.submit(pool, now.pool_slot)?;
        self.pending = None;
        Ok(action)
    }
}
