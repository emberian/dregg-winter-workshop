//! Receiver-owned premises for a recovery plan over the personal machine.
//! A fresh read validates both children through their original SDK readers.
//! It issues no grant, liquidity promise or chain-finality certificate.
use super::view::{Heads, Lease, ReturnView};
use crate::{
    service_watch::{PayerEvidence, SettlementStatus},
    spine_vault::origin::recovery::OriginWatch,
};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::{
    bushel_host::{CallAuthenticator, FloorChecker},
    lair::{continuation::Policy, Lair},
};
use std::path::Path;

type Id = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Service {
    /// A checked request exists. The worker proof and fresh exercise of the
    /// grant are separate obligations. No payout has been observed.
    Requested(Id),
    /// Consumption alone cannot tell which outcome won.
    Reconcile,
    /// No live request. An old attempt may still need reconciliation.
    Observe,
    /// Authenticated channel outcome. Matching the last local attempt
    /// is independent from knowing which channel outcome occurred.
    Applied {
        paid: u64,
        refunded: u64,
        matches_attempt: Option<bool>,
    },
}

/// Use with the same externally authenticated current heads. The private
/// constructor deliberately cannot accept an arbitrary ReturnView value.
pub struct Checked {
    view: ReturnView,
    scope: Id,
    channel: Id,
}

impl Checked {
    #[allow(clippy::too_many_arguments)]
    pub fn read<
        A: CallAuthenticator,
        F: FloorChecker,
        B: CallAuthenticator + Clone,
        G: FloorChecker + Clone,
    >(
        current: impl FnMut() -> Result<Heads, String>,
        policy: &Policy,
        dir: &Path,
        home: Lair<A, F>,
        origin: &OriginWatch,
        lease: &Lease<'_, B, G>,
        payer: Option<PayerEvidence<'_>>,
    ) -> Result<Self, String> {
        let view = ReturnView::read(current, policy, dir, home, origin, lease, payer)?;
        let channel = lease.terms.app_tag();
        let authority = lease.authority;
        let scope = sha256(&[
            b"DREGG/recovery/personal/v1",
            &policy.kernel,
            &policy.lair_id.to_le_bytes(),
            &policy.lane.genesis,
            &policy.lane.program,
            &view.intent,
            &view.heads.payment.funding,
            &view.heads.payment.admission,
            &channel,
            &authority.host_id,
            &authority.owner.to_le_bytes(),
            &authority.holder.to_le_bytes(),
            &authority.slot.to_le_bytes(),
            &authority.target.0.to_le_bytes(),
            &authority.target.1.to_le_bytes(),
        ]);
        Ok(Self {
            view,
            scope,
            channel,
        })
    }

    /// Reads do not lock either source. Recheck immediately before reserving
    /// or exercising rights. The action itself must check its predecessor.
    pub fn ensure_current(&self, current: Heads) -> Result<(), String> {
        if self.view.heads != current {
            return Err("coverage premises changed".into());
        }
        Ok(())
    }
    pub fn scope(&self) -> Id {
        self.scope
    }
    pub fn heads(&self) -> Heads {
        self.view.heads
    }
    pub fn intent(&self) -> Id {
        self.view.intent
    }
    pub fn channel(&self) -> Id {
        self.channel
    }
    pub fn view(&self) -> &ReturnView {
        &self.view
    }
    /// Preserve the controller's pending request independently of the
    /// channel result. A terminal marker does not silently erase intent.
    pub fn pending(&self) -> Option<Id> {
        self.view.service.pending
    }
    pub fn service(&self) -> Service {
        match self.view.service.settlement {
            SettlementStatus::ConsumedUnknown => Service::Reconcile,
            SettlementStatus::Applied { paid, refunded, .. } => Service::Applied {
                paid,
                refunded,
                matches_attempt: self.view.service.payout_matches_attempt(),
            },
            SettlementStatus::Unspent => self
                .view
                .service
                .pending
                .map_or(Service::Observe, Service::Requested),
        }
    }
    /// Bind a downstream plan to all observed heads and clocks. This digest
    /// names the premises only. It is publicly reproducible, not a signature.
    pub fn premise_id(&self) -> Id {
        let h = self.view.heads;
        sha256(&[
            b"DREGG/recovery/premises/v1",
            &self.scope,
            &h.payment.funding,
            &h.payment.admission,
            &h.terminal,
            &h.service.ledger,
            &h.service.grants,
            &h.service.controller,
            &h.grant_era.to_le_bytes(),
            &h.pool_slot.to_le_bytes(),
        ])
    }
}

#[cfg(test)]
#[path = "coverage_tests.rs"]
mod tests;

/// Independently retained heads at a prepared payment latch. A draft is
/// selected, but no successful completion or payment is implied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PendingHeads {
    pub payment: panzk_zkvm::lair::continuation::Pin,
    pub draft: Id,
    pub service: super::view::ServiceHead,
    pub finish_grants: [u8; 50],
    pub grant_era: u64,
    pub pool_slot: u64,
}

pub struct Pending {
    heads: PendingHeads,
    intent: Id,
    channel: Id,
    approval: Id,
    challenge: Id,
    service: crate::delegated_watch::CollectionProgress,
}
impl Pending {
    #[allow(clippy::too_many_arguments)]
    pub fn read<
        A: CallAuthenticator,
        F: FloorChecker,
        B: CallAuthenticator + Clone,
        G: FloorChecker + Clone,
        H: FloorChecker,
    >(
        mut current: impl FnMut() -> Result<PendingHeads, String>,
        policy: &Policy,
        dir: &Path,
        home: impl Fn() -> Lair<A, F>,
        lease: &Lease<'_, B, G>,
        grants: &panzk_zkvm::bushel_host::BushelHost<panzk_zkvm::spined::Mldsa44Keyring, H>,
        right: &super::finish::FinishRight,
        mandate: &[u8; dreggference_wire::mldsa44::MLDSA44_SIG_LEN],
    ) -> Result<Self, String> {
        let heads = current()?;
        if grants.caps().table_root() != heads.finish_grants {
            return Err("stale finish grants".into());
        }
        let (approved, draft) = policy
            .finish_binding(dir, heads.payment)
            .map_err(|e| e.to_string())?;
        if draft != heads.draft {
            return Err("wrong prepared draft".into());
        }
        let approval = super::finish::FinishRight::approval_id(&approved);
        let intent = policy
            .opening(home(), &approved)
            .map_err(|e| e.to_string())?
            .0
            .intent_id();
        if policy
            .find(dir, home(), &approved)
            .map_err(|e| e.to_string())?
            != heads.payment
        {
            return Err("wrong funding decision".into());
        }
        let challenge = right.challenge(
            grants,
            heads.grant_era,
            approval,
            heads.payment,
            draft,
            &policy.owner,
            mandate,
        )?;
        let service = lease.progress(
            heads.service,
            crate::delegated_watch::WatchTime {
                grant_era: heads.grant_era,
                pool_slot: heads.pool_slot,
            },
            None,
        )?;
        if current()? != heads {
            return Err("pending premises changed".into());
        }
        Ok(Self {
            heads,
            intent,
            channel: lease.terms.app_tag(),
            approval,
            challenge,
            service,
        })
    }
    /// Public commitment to the checked pending inputs. This is neither
    /// the holder's answer signature nor an allocation of recovery funds.
    pub fn premise_id(&self) -> Id {
        let h = self.heads;
        sha256(&[
            b"DREGG/recovery/pending/v1",
            &self.challenge,
            &self.intent,
            &self.channel,
            &h.payment.funding,
            &h.payment.admission,
            &h.draft,
            &h.finish_grants,
            &h.service.ledger,
            &h.service.grants,
            &h.service.controller,
            &h.grant_era.to_le_bytes(),
            &h.pool_slot.to_le_bytes(),
        ])
    }
    pub fn heads(&self) -> PendingHeads {
        self.heads
    }
    pub fn intent(&self) -> Id {
        self.intent
    }
    pub fn channel(&self) -> Id {
        self.channel
    }
    pub fn approval(&self) -> Id {
        self.approval
    }
    /// A holder still needs to sign this and submit it through FinishGate,
    /// which rechecks live authority. Reading this digest spends nothing.
    pub fn challenge(&self) -> Id {
        self.challenge
    }
    pub fn service(&self) -> &crate::delegated_watch::CollectionProgress {
        &self.service
    }
    pub fn ensure_current(&self, heads: PendingHeads) -> Result<(), String> {
        if heads == self.heads {
            Ok(())
        } else {
            Err("pending premises changed".into())
        }
    }
}
