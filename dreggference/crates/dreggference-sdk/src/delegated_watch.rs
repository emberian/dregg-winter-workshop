//! Controller-side authorization for one watch. Supply an authoritative host,
//! pool and clocks. Persist the updated watch before an external attempt.
//! A restart discards pending recommendations. No signing authority travels.
use crate::{
    dreggfi_router::{ChainShieldedPool, WalletPublicDescriptor},
    service_watch::{ServiceWatch, WatchAction},
};
use dreggference_wire::receipt::sha256;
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
struct Pending {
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
    /// Supersede any previous request only after the encrypted handoff succeeds.
    pub fn observe<A: CallAuthenticator, F: FloorChecker>(
        &mut self,
        host: &BushelHost<A, F>,
        pool: &ChainShieldedPool,
        now: WatchTime,
    ) -> Result<WatchObservation, String> {
        let cap = self.authority.permission(host, OBSERVE, now)?;
        let action = self.watch.plan(pool, now.pool_slot)?;
        let (wire, pin) = self.watch.seal_for(&self.recipient)?;
        self.pending = Some(Pending { cap, pin, action });
        Ok(WatchObservation {
            encrypted: wire,
            pin,
            capability: cap,
        })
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
