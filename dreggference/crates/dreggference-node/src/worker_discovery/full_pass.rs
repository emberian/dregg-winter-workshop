//! Bind a buyer's Pool5 tender to the identities already enrolled in discovery.
//!
//! An advert identifies the signer claiming an endpoint. It does not
//! prove possession of that endpoint or quote sampled tokens.
//! The operator separately signs an SDK offer over a request whose policy
//! commits to the approved routes and to the registered replay commitment.
//! Matrix prices, packed row counts and layer claims never become token terms.
//! A quote does not reserve capacity or prove that a worker served anything.

pub mod queue;

use super::{normalize_endpoint, DiscoveryError, OperatorChainState, WorkerClusterDirectory};
use crate::paid_service::REGISTERED;
use dreggference_sdk::provider_market::{
    BuyerPolicy, Market, MarketError, Plan, Request, SignedOffer, WorkerPin,
};
use dreggference_wire::{pool5::pool5_scope, receipt::sha256};
use std::collections::{BTreeMap, BTreeSet};

type Digest = [u8; 32];

/// The buyer chooses the operator, endpoint and authorized payout independently
/// of the offer relay. Supply current operator state from a trusted reader,
/// including a fresh read when awarding. Slice order is the buyer's tie-break.
#[derive(Clone, Copy)]
pub struct Bidder<'a> {
    pub operator: Digest,
    pub endpoint: &'a str,
    pub payee: Digest,
    pub state: &'a OperatorChainState,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Route {
    pub operator: Digest,
    pub endpoint: String,
}

#[derive(Debug)]
pub struct Award {
    pub plan: Plan,
    /// One verified endpoint per lease, in lease order.
    pub routes: Vec<Route>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum AdmissionError {
    Discovery(DiscoveryError),
    Market(MarketError),
    WrongPool,
    RosterChanged,
    SlotRegressed,
}

impl std::fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "full-pass admission {self:?}")
    }
}
impl std::error::Error for AdmissionError {}

impl From<DiscoveryError> for AdmissionError {
    fn from(e: DiscoveryError) -> Self {
        Self::Discovery(e)
    }
}
impl From<MarketError> for AdmissionError {
    fn from(e: MarketError) -> Self {
        Self::Market(e)
    }
}

/// A buyer's invitation. Both the buyer and an operator can reconstruct the
/// exact request locally from the same ordered roster before signing. Never
/// trust a policy digest supplied by an untrusted relay.
pub struct FullPassTender {
    original: Request,
    request: Request,
    pool_id: Digest,
    invited_at: u64,
}

struct Roster {
    policy: Digest,
    pins: Vec<WorkerPin>,
    routes: BTreeMap<Digest, Route>,
}

impl WorkerClusterDirectory {
    fn full_pass_roster(
        &self,
        base: &Request,
        pool_id: &Digest,
        bidders: &[Bidder<'_>],
        slot: u64,
    ) -> Result<Roster, AdmissionError> {
        if pool5_scope(&self.program_id, &self.cluster_genesis, pool_id) != base.scope {
            return Err(AdmissionError::WrongPool);
        }
        if base.deadline <= slot
            || [base.model_plan, base.policy, base.id, base.buyer].contains(&[0; 32])
        {
            return Err(MarketError::BadRequest.into());
        }
        if bidders.is_empty() {
            return Err(MarketError::NoEligibleOffer.into());
        }
        let mut operators = BTreeSet::new();
        let mut wallets = BTreeSet::new();
        let mut routes = BTreeMap::new();
        let mut pins = Vec::with_capacity(bidders.len());
        let mut policy = sha256(&[
            b"dreggference/full-pass/roster/v1",
            &REGISTERED,
            &self.model_id.to_le_bytes(),
            &self.manifest_root,
            &self.min_bond.to_le_bytes(),
            &self.max_advert_age_slots.to_le_bytes(),
            &base.model_plan,
            &base.policy,
            &(bidders.len() as u64).to_le_bytes(),
        ]);
        for b in bidders {
            let endpoint = normalize_endpoint(b.endpoint)?;
            let advert = &self
                .workers
                .get(&(b.operator, endpoint.clone()))
                .ok_or(DiscoveryError::NoHealthyWorker)?
                .advert;
            // Reuse both advert signatures, the current bond and the registered
            // identities. Avoid accepting a caller-constructed VerifiedWorker.
            self.verify_advert(advert, b.state, slot)?;
            let key_hash = advert.mldsa44_pk_hash();
            if b.payee == [0; 32]
                || b.payee == base.buyer
                || !operators.insert(b.operator)
                || !wallets.insert(b.payee)
                || routes.contains_key(&key_hash)
            {
                return Err(MarketError::InvalidPins.into());
            }
            // Omit volatile load, advert timestamp and matrix-only prices.
            // Fresh heartbeats may arrive between solicitation and award.
            policy = sha256(&[
                b"dreggference/full-pass/route/v1",
                &policy,
                &b.operator,
                &b.state.identity.generation.to_le_bytes(),
                &advert.ed448_pk,
                &key_hash,
                &b.payee,
                endpoint.as_bytes(),
            ]);
            pins.push(WorkerPin {
                key_hash,
                payee: b.payee,
            });
            routes.insert(
                key_hash,
                Route {
                    operator: b.operator,
                    endpoint,
                },
            );
        }
        Ok(Roster {
            policy,
            pins,
            routes,
        })
    }

    /// Supply a fresh one-use request with the independently computed model
    /// plan and disclosure/sampling policy, plus the buyer's target pool ID.
    pub fn full_pass_tender(
        &self,
        original: Request,
        pool_id: Digest,
        bidders: &[Bidder<'_>],
        slot: u64,
    ) -> Result<FullPassTender, AdmissionError> {
        let roster = self.full_pass_roster(&original, &pool_id, bidders, slot)?;
        Ok(FullPassTender {
            original,
            pool_id,
            invited_at: slot,
            request: Request {
                policy: roster.policy,
                ..original
            },
        })
    }
}

impl FullPassTender {
    /// Use this exact request in Offer::sign after accepting the service terms.
    pub fn request(&self) -> Request {
        self.request
    }

    /// Validate the original invitation against the latest directory and
    /// independently read chain states, then use SDK price, cap, timing,
    /// equivocation and replay checks. Failure never consumes the request ID.
    /// Validate actual funding separately with Plan::check_terms and the bank.
    pub fn award(
        &self,
        directory: &WorkerClusterDirectory,
        bidders: &[Bidder<'_>],
        slot: u64,
        market: &mut Market,
        policy: &BuyerPolicy,
        offers: &[SignedOffer],
    ) -> Result<Award, AdmissionError> {
        if slot < self.invited_at {
            return Err(AdmissionError::SlotRegressed);
        }
        let roster = directory.full_pass_roster(&self.original, &self.pool_id, bidders, slot)?;
        if roster.policy != self.request.policy {
            return Err(AdmissionError::RosterChanged);
        }
        let plan = market.award(&self.request, policy, &roster.pins, offers, slot)?;
        let routes = plan
            .leases
            .iter()
            .map(|l| roster.routes[&l.key_hash].clone())
            .collect();
        Ok(Award { plan, routes })
    }
}
