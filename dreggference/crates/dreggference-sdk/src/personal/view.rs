//! Private controller read. The caller authenticates the inventory, live
//! heads and clocks independently. This gives a stable read across two
//! sources, never an atomic cross-ledger spend or a signing capability.
use crate::{
    delegated_watch::{CollectionProgress, DelegatedWatch, WatchAuthority, WatchTime},
    dreggfi_router::{ChainShieldedPool, WalletPublicDescriptor},
    service_watch::{PayerEvidence, SettlementStatus},
    spine_vault::origin::{recovery::OriginWatch, reservation},
};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_zkvm::{
    bushel_host::{BushelHost, CallAuthenticator, Digest50, FloorChecker},
    lair::{
        continuation::{Pin, Policy},
        Lair,
    },
};
use std::path::Path;

type Id = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServiceHead {
    pub ledger: Id,
    pub grants: Digest50,
    pub controller: Id,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Heads {
    pub payment: Pin,
    pub terminal: Id,
    pub service: ServiceHead,
    pub grant_era: u64,
    pub pool_slot: u64,
}

pub struct Lease<'a, A: CallAuthenticator, F: FloorChecker> {
    pub grants: &'a BushelHost<A, F>,
    pub authority: WatchAuthority,
    pub recipient: WalletPublicDescriptor,
    pub custody: &'a FaceIdPrfCustody,
    pub terms: Pool5PayWordChannelTerms,
    pub ledger_bytes: &'a [u8],
    pub grant_bytes: &'a [u8],
    pub watch_bytes: &'a [u8],
}

impl<A: CallAuthenticator + Clone, F: FloorChecker + Clone> Lease<'_, A, F> {
    /// Progress updates cursors. Restore a disposable controller, leaving
    /// the durable one untouched, including on a rejected mixed read.
    pub fn progress(
        &self,
        pins: ServiceHead,
        now: WatchTime,
        payer: Option<PayerEvidence<'_>>,
    ) -> Result<CollectionProgress, String> {
        let pool = ChainShieldedPool::reopen_ledger(self.ledger_bytes, pins.ledger)?;
        let host = BushelHost::restore_checkpoint(self.grants, self.grant_bytes, &pins.grants)
            .map_err(|e| e.to_string())?;
        let mut watch = DelegatedWatch::restore(
            &pool,
            now.pool_slot,
            self.terms,
            self.custody,
            self.authority,
            self.recipient.clone(),
            self.watch_bytes,
            pins.controller,
        )?;
        watch.progress(&host, &pool, now, payer)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct ReturnView {
    pub heads: Heads,
    pub intent: Id,
    pub origin_lamports: u64,
    /// Some only when the SDK restored the note and verified the insertion
    /// root. A current spend still needs ownership and non-consumption.
    pub destination_wei: Option<u128>,
    /// Cumulative voucher value in lease units. This is not a payout.
    pub voucher_value: u64,
    pub service: CollectionProgress,
}

impl ReturnView {
    pub fn read<
        A: CallAuthenticator,
        F: FloorChecker,
        B: CallAuthenticator + Clone,
        G: FloorChecker + Clone,
    >(
        mut current: impl FnMut() -> Result<Heads, String>,
        policy: &Policy,
        dir: &Path,
        home: Lair<A, F>,
        origin: &OriginWatch,
        lease: &Lease<'_, B, G>,
        payer: Option<PayerEvidence<'_>>,
    ) -> Result<Self, String> {
        let heads = current()?;
        let out = policy
            .recover_at(dir, heads.payment, home, Some(heads.terminal))
            .map_err(|e| e.to_string())?;
        let snapshot = origin
            .resume(
                policy.lane.genesis,
                reservation(origin.program, out.intent),
                policy.lane.program.into(),
                &out.confirmed.terminal,
                None,
            )
            .ok_or("wrong origin watch")?;
        let opening = snapshot.destination_opening();
        if out.confirmed.destination_root != opening.as_ref().map(|o| o.root) {
            return Err("destination root mismatch".into());
        }
        let service = lease.progress(
            heads.service,
            WatchTime {
                grant_era: heads.grant_era,
                pool_slot: heads.pool_slot,
            },
            payer,
        )?;
        if current()? != heads {
            return Err("observation changed during read".into());
        }
        Ok(Self {
            heads,
            intent: out.intent,
            origin_lamports: out.confirmed.amount,
            destination_wei: opening.map(|o| o.note.amount),
            voucher_value: u64::from(service.verified_ticks)
                .checked_mul(lease.terms.unit_price)
                .ok_or("voucher amount overflows")?,
            service,
        })
    }
}

impl std::fmt::Display for ReturnView {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            f,
            "As of grant era {} and pool slot {}",
            self.heads.grant_era, self.heads.pool_slot
        )?;
        let n = self.origin_lamports;
        match self.destination_wei {
            Some(v)=>writeln!(f,"Payment  Solver received {n} lamports. Recovered the {v} wei note opening. Check current spend status.")?,
            None=>writeln!(f,"Payment  Maker refunded {n} lamports. No destination note.")?,
        }
        write!(
            f,
            "Service  {} verified ticks worth {} lease units. ",
            self.service.verified_ticks, self.voucher_value
        )?;
        match self.service.settlement {
            SettlementStatus::ConsumedUnknown => {
                write!(f, "Channel consumed. Reconcile with payer history.")?
            }
            SettlementStatus::Applied { paid, refunded, .. } => write!(
                f,
                "Payer history shows {paid} paid and {refunded} refunded. Nothing left to collect."
            )?,
            SettlementStatus::Unspent if self.service.pending.is_some() => write!(
                f,
                "Channel unspent. Delegate may request collection. Worker proof still required."
            )?,
            SettlementStatus::Unspent if self.service.last_attempt.is_some() => {
                write!(f, "Attempt recorded. Recheck the channel before retrying.")?
            }
            SettlementStatus::Unspent => write!(f, "Channel unspent. No live collection request.")?,
        }
        Ok(())
    }
}
