//! Custody to anonymous tab, as one typed flow over the broker socket.
//!
//! An owner who spends a `DRGPOOL2` pool note into a `DRGTAB01` escrow needs three things from
//! custody, in order:
//!
//! 1. the PayWord root of the tab's chain, derived by the broker from a seed that never leaves
//!    it ([`Client::tab_pay_root`]);
//! 2. the owner's signed tab policy agreeing to the exact `OPEN_ANON_POOL_TAB` terms
//!    ([`keygate_solana_policy::channel::ChannelPolicy::authorize_open_anon_pool_tab`]);
//! 3. per answer, the next `DTIK0001` tick preimage ([`Client::release_tab_tick`]).
//!
//! [`Client::open_anon_pool_tab`] does the first two and returns [`AnonPoolTabCredentials`]:
//! the compact [`PoolTabTerms`] the open instruction carries and the expanded [`OpenPqTabArgs`]
//! the escrow is created with. Those are the inputs of `dreggference_sdk::pool_tab::PoolTabSession`,
//! which derives the escrow address and builds the instruction.

use crate::client::Client;
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{pool_payword_id, tab_chain_id, OpenPqTabArgs, PoolTabTerms};
use keygate_core::proto::{Request, Response};
use keygate_solana_policy::channel::{custody_epoch, ChannelError, ChannelPolicy, TabTickRelease};
use std::io;

/// The tab an owner wants opened from one pool spend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolTabIntent {
    /// Broker key slot holding the tab authority and the PayWord seed.
    pub key_id: [u8; 32],
    /// `keygate_solana_policy::channel::settle_dom` of the deployment (program and cluster)
    /// the escrow is opened on.
    pub settle_dom: [u8; 32],
    pub pool_id: [u8; 32],
    /// Spend nullifier of the pool note: the tab's `allowance_id`.
    pub nullifier: [u8; 32],
    /// Pool denomination in lamports: the tab's whole deposit.
    pub denomination: u64,
    /// Worker's Solana address.
    pub worker: [u8; 32],
    /// Worker's `OperatorId`.
    pub worker_ed448_id: [u8; 32],
    /// Receives the unclaimed deposit and rent at expiry.
    pub refund_owner: [u8; 32],
    pub payer_pq_root: [u8; 32],
    pub max_ticks: u32,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub model_id: u64,
}

impl AnonPoolTabIntent {
    /// The `(payword_id, chain_id)` this tab's PayWord chain is bound to. Neither depends on the
    /// escrow address, so the chain exists before the tab does.
    pub fn payword_chain(&self) -> ([u8; 32], [u8; 32]) {
        let payword_id = pool_payword_id(sha256, &self.pool_id, &self.nullifier);
        let chain_id = tab_chain_id(
            sha256,
            &payword_id,
            &self.nullifier,
            &self.payer_pq_root,
            &self.worker,
            &self.worker_ed448_id,
        );
        (payword_id, chain_id)
    }
}

/// What custody hands the payer of an anonymous pool tab.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolTabCredentials {
    /// `tab_id` of every `DTIK0001` / `DVCH0001` frame of this tab.
    pub payword_id: [u8; 32],
    pub chain_id: [u8; 32],
    /// The `92 B` terms `OPEN_ANON_POOL_TAB` carries, with the broker's `pay_root`.
    pub terms: PoolTabTerms,
    /// The full escrow terms those expand to, as the owner's policy authorized them.
    pub open: OpenPqTabArgs,
}

#[derive(Debug, thiserror::Error)]
pub enum AnonTabError {
    #[error(transparent)]
    Io(#[from] io::Error),
    /// The owner's policy does not authorize this open.
    #[error("tab policy refused the open: {0}")]
    Policy(#[from] ChannelError),
    #[error("broker refused: {0}")]
    Broker(String),
    /// The broker's answer, or the caller's request, is about another tab.
    #[error("tab mismatch: {0}")]
    Mismatch(&'static str),
}

impl Client {
    /// The broker's PayWord root `H^{max_ticks}(pay_seed)` for `(key_id, tab_id, chain_id)` on
    /// the deployment named by `settle_dom`.
    pub async fn tab_pay_root(
        &mut self,
        key_id: [u8; 32],
        tab_id: [u8; 32],
        chain_id: [u8; 32],
        settle_dom: [u8; 32],
        max_ticks: u32,
    ) -> Result<[u8; 32], AnonTabError> {
        let request = Request::TabPayRoot { key_id, tab_id, chain_id, settle_dom, max_ticks };
        match self.call(&request).await? {
            Response::TabPayRoot { pay_root } => Ok(pay_root),
            Response::Error(refusal) => Err(AnonTabError::Broker(refusal.to_string())),
            _ => Err(AnonTabError::Broker("unexpected answer to tab-pay-root".into())),
        }
    }

    /// Fetch the broker's PayWord root for `intent` and check the resulting
    /// `OPEN_ANON_POOL_TAB` terms against the owner's `policy` at `now_slot` and `now_unix_s`.
    /// `policy` must be the one installed in the broker for this tab: its `channel_id` is the
    /// tab's `payword_id`. The open is refused when `intent.settle_dom` is not the deployment
    /// the policy is bound to, or when the policy has expired.
    pub async fn open_anon_pool_tab(
        &mut self,
        policy: &ChannelPolicy,
        intent: &AnonPoolTabIntent,
        now_slot: u64,
        now_unix_s: u64,
    ) -> Result<AnonPoolTabCredentials, AnonTabError> {
        let (payword_id, chain_id) = intent.payword_chain();
        if policy.key_id != intent.key_id || policy.channel_id != payword_id || policy.chain_id != chain_id {
            return Err(AnonTabError::Mismatch("the policy is for another tab"));
        }
        if policy.settle_dom != intent.settle_dom {
            return Err(AnonTabError::Policy(ChannelError::SettlementDomainMismatch));
        }
        policy.check_not_expired(custody_epoch(now_unix_s))?;
        let pay_root = self
            .tab_pay_root(intent.key_id, payword_id, chain_id, intent.settle_dom, intent.max_ticks)
            .await?;
        let terms = PoolTabTerms {
            pay_root,
            payer_pq_root: intent.payer_pq_root,
            max_ticks: intent.max_ticks,
            expiry_slot: intent.expiry_slot,
            claim_grace_slots: intent.claim_grace_slots,
            model_id: intent.model_id,
        };
        let open = policy.authorize_open_anon_pool_tab(
            &intent.worker,
            &intent.worker_ed448_id,
            &intent.refund_owner,
            intent.denomination,
            &intent.nullifier,
            &terms,
            now_slot,
            &intent.settle_dom,
            custody_epoch(now_unix_s),
        )?;
        Ok(AnonPoolTabCredentials { payword_id, chain_id, terms, open })
    }

    /// Ask the broker for the tick preimage `release` names and return its `108 B` `DTIK0001`
    /// frame. The answer is checked against `credentials`, so a frame of another tab or chain is
    /// never handed on.
    pub async fn release_tab_tick(
        &mut self,
        credentials: &AnonPoolTabCredentials,
        release: &TabTickRelease,
    ) -> Result<Vec<u8>, AnonTabError> {
        if release.tab_id != credentials.payword_id {
            return Err(AnonTabError::Mismatch("the release names another tab"));
        }
        match self.call(&Request::TabTickRelease { action: release.to_dcbor_bytes() }).await? {
            Response::TabTickReleased {
                tab_id,
                allowance_id,
                chain_id,
                pay_root,
                tick,
                max_ticks,
                unit_price,
                frame_wire,
                ..
            } => {
                if tab_id != credentials.payword_id
                    || allowance_id != credentials.open.allowance_id
                    || chain_id != credentials.chain_id
                    || pay_root != credentials.terms.pay_root
                    || max_ticks != credentials.terms.max_ticks
                    || unit_price != credentials.open.unit_price
                    || tick != release.tick
                {
                    return Err(AnonTabError::Mismatch("the broker released a tick of another tab"));
                }
                Ok(frame_wire)
            }
            Response::Error(refusal) => Err(AnonTabError::Broker(refusal.to_string())),
            _ => Err(AnonTabError::Broker("unexpected answer to tab-tick-release".into())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intent_chain_is_the_chain_the_policy_check_derives() {
        let intent = AnonPoolTabIntent {
            key_id: [1; 32],
            settle_dom: [10; 32],
            pool_id: [2; 32],
            nullifier: [3; 32],
            denomination: 1_000_000,
            worker: [4; 32],
            worker_ed448_id: [5; 32],
            refund_owner: [6; 32],
            payer_pq_root: [7; 32],
            max_ticks: 100,
            expiry_slot: 5_000,
            claim_grace_slots: 400,
            model_id: 9,
        };
        let (payword_id, chain_id) = intent.payword_chain();
        assert_eq!(payword_id, pool_payword_id(sha256, &intent.pool_id, &intent.nullifier));
        // `authorize_open_pq_tab` derives the chain from the policy's `channel_id` and the
        // expanded terms' allowance (the nullifier): the same value.
        let terms = PoolTabTerms {
            pay_root: [8; 32],
            payer_pq_root: intent.payer_pq_root,
            max_ticks: intent.max_ticks,
            expiry_slot: intent.expiry_slot,
            claim_grace_slots: intent.claim_grace_slots,
            model_id: intent.model_id,
        };
        let open = terms
            .expand(sha256, intent.denomination, &intent.nullifier, &intent.worker_ed448_id, &intent.refund_owner)
            .unwrap();
        assert_eq!(open.allowance_id, intent.nullifier);
        assert_eq!(open.unit_price, intent.denomination / u64::from(intent.max_ticks));
        assert_eq!(
            chain_id,
            tab_chain_id(sha256, &payword_id, &open.allowance_id, &open.payer_pq_root, &intent.worker, &open.worker_ed448_id)
        );
    }
}
