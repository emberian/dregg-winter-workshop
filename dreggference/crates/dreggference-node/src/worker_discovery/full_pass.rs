//! Bind a buyer's Pool5 tender to the identities already enrolled in discovery.
//!
//! An advert identifies the signer claiming an endpoint. It does not
//! prove possession of that endpoint or quote sampled tokens.
//! The operator separately signs an SDK offer over a request whose policy
//! commits to the approved routes and to the registered replay commitment.
//! Matrix prices, packed row counts and layer claims never become token terms.
//! A quote does not reserve capacity or prove that a worker served anything.

pub mod queue;
mod decision;
pub use decision::ReservationTask;

#[cfg(test)]
mod discovery_tests;
#[cfg(any(test, feature = "litesvm-harness"))]
pub mod fixture;

use super::{normalize_endpoint, DiscoveryError, OperatorChainState, WorkerClusterDirectory};
use crate::paid_service::REGISTERED;
use dreggference_sdk::provider_market::{
    BuyerPolicy, Market, MarketError, Plan, Request, SignedOffer, WorkerPin, MAX_BIDDERS, MAX_BIDS,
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
    BidderSetChanged,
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
    operators: Vec<Digest>,
}

/// The invited providers in buyer order. Preserve this order, and read
/// each chain state again for award and activation. Replacing a provider
/// after solicitation requires a fresh tender and fresh signed asks.
pub struct Invitation<'a> {
    pub tender: FullPassTender,
    pub bidders: Vec<Bidder<'a>>,
    /// Candidate index and refusal, for retries without exposing job data.
    pub skipped: Vec<(usize, AdmissionError)>,
}

struct Roster {
    policy: Digest,
    pins: Vec<WorkerPin>,
    routes: BTreeMap<Digest, Route>,
}

#[derive(Default)]
struct Distinct {
    operators: BTreeSet<Digest>,
    endpoints: BTreeSet<String>,
    keys: BTreeSet<Digest>,
    wallets: BTreeSet<Digest>,
}

impl Distinct {
    fn admit(
        &mut self,
        route: &Route,
        key: Digest,
        payee: Digest,
        buyer: Digest,
    ) -> Result<(), AdmissionError> {
        if payee == [0; 32]
            || payee == buyer
            || self.operators.contains(&route.operator)
            || self.endpoints.contains(&route.endpoint)
            || self.keys.contains(&key)
            || self.wallets.contains(&payee)
        {
            return Err(MarketError::InvalidPins.into());
        }
        // Record all four together. A rejected alias cannot poison a later route.
        self.operators.insert(route.operator);
        self.endpoints.insert(route.endpoint.clone());
        self.keys.insert(key);
        self.wallets.insert(payee);
        Ok(())
    }
}

impl WorkerClusterDirectory {
    // Independently check the directory entry every time we rely on it.
    // A signed offer fixes the per-token price. No matrix rate or row
    // count is converted into a whole-pass service promise.
    fn full_pass_route(
        &self,
        bidder: Bidder<'_>,
        slot: u64,
        fresh_through: u64,
    ) -> Result<(Digest, Route), AdmissionError> {
        let endpoint = normalize_endpoint(bidder.endpoint)?;
        let advert = &self
            .workers
            .get(&(bidder.operator, endpoint.clone()))
            .ok_or(DiscoveryError::NoHealthyWorker)?
            .advert;
        let current = self.verify_advert(advert, bidder.state, slot)?;
        if fresh_through.saturating_sub(advert.payload.announced_slot) > self.max_advert_age_slots {
            return Err(DiscoveryError::StaleSlot.into());
        }
        if current.operator != bidder.operator || current.endpoint != endpoint {
            return Err(DiscoveryError::OperatorMismatch.into());
        }
        if advert.payload.col_shard_assignment.is_some() {
            return Err(DiscoveryError::IncompleteShardRoster.into());
        }
        let layers = u16::try_from(bidder.state.model.num_layers)
            .map_err(|_| DiscoveryError::LayersOutOfModel)?;
        current.require_layers(0, layers)?;
        Ok((
            advert.mldsa44_pk_hash(),
            Route {
                operator: current.operator,
                endpoint,
            },
        ))
    }

    /// Select from independently ingested adverts and the buyer's ordered
    /// allowlist. An unavailable or duplicated endpoint cannot deny service
    /// by excluding a different operator. Use this before collecting bids.
    /// A live verification failure after solicitation invalidates the roster.
    pub fn discover_full_pass<'a>(
        &self,
        original: Request,
        pool_id: Digest,
        candidates: &[Bidder<'a>],
        slot: u64,
    ) -> Result<Invitation<'a>, AdmissionError> {
        self.discover_full_pass_through(original, pool_id, candidates, slot, slot)
    }

    /// For asynchronous bidding, filter before collecting signatures. A
    /// candidate must be valid now and remain fresh through the proposed
    /// award slot (inclusive), without relying on a heartbeat. Revalidate
    /// all invited identities at award. A withdrawal, rotation or subsequent
    /// failure still requires a fresh roster, request ID and signed offers.
    pub fn discover_full_pass_through<'a>(
        &self,
        original: Request,
        pool_id: Digest,
        candidates: &[Bidder<'a>],
        slot: u64,
        award_by: u64,
    ) -> Result<Invitation<'a>, AdmissionError> {
        if award_by < slot || award_by >= original.deadline {
            return Err(MarketError::BadRequest.into());
        }
        let mut skipped = Vec::new();
        let (roster, bidders) = self.resolve_roster(
            &original,
            &pool_id,
            candidates,
            slot,
            award_by,
            Some(&mut skipped),
        )?;
        Ok(Invitation {
            tender: FullPassTender::bind(original, pool_id, slot, roster.policy, &bidders),
            bidders,
            skipped,
        })
    }

    fn full_pass_roster(
        &self,
        base: &Request,
        pool_id: &Digest,
        bidders: &[Bidder<'_>],
        slot: u64,
    ) -> Result<Roster, AdmissionError> {
        self.resolve_roster(base, pool_id, bidders, slot, slot, None)
            .map(|(roster, _)| roster)
    }

    // Collect failures only during initial discovery. From solicitation
    // onwards every invited route must still pass at the observed slot.
    fn resolve_roster<'a>(
        &self,
        base: &Request,
        pool_id: &Digest,
        bidders: &[Bidder<'a>],
        slot: u64,
        fresh_through: u64,
        mut skipped: Option<&mut Vec<(usize, AdmissionError)>>,
    ) -> Result<(Roster, Vec<Bidder<'a>>), AdmissionError> {
        if pool5_scope(&self.program_id, &self.cluster_genesis, pool_id) != base.scope {
            return Err(AdmissionError::WrongPool);
        }
        if base.deadline <= slot
            || [base.model_plan, base.policy, base.id, base.buyer].contains(&[0; 32])
        {
            return Err(MarketError::BadRequest.into());
        }
        if bidders.len() > MAX_BIDDERS {
            return Err(MarketError::BatchLimit.into());
        }
        let mut seen = Distinct::default();
        let mut routes = BTreeMap::new();
        let mut pins = Vec::with_capacity(bidders.len());
        let mut selected = Vec::with_capacity(bidders.len());
        for (index, &b) in bidders.iter().enumerate() {
            let verified =
                self.full_pass_route(b, slot, fresh_through)
                    .and_then(|(key_hash, route)| {
                        seen.admit(&route, key_hash, b.payee, base.buyer)?;
                        Ok((key_hash, route))
                    });
            match verified {
                Ok((key_hash, route)) => {
                    pins.push(WorkerPin {
                        key_hash,
                        payee: b.payee,
                    });
                    routes.insert(key_hash, route);
                    selected.push(b);
                }
                Err(e) => match &mut skipped {
                    Some(report) => report.push((index, e)),
                    None => return Err(e),
                },
            }
        }
        if selected.is_empty() {
            return Err(MarketError::NoEligibleOffer.into());
        }
        let mut policy = sha256(&[
            b"dreggference/full-pass/roster/v2",
            &REGISTERED,
            &self.model_id.to_le_bytes(),
            &self.manifest_root,
            &self.min_bond.to_le_bytes(),
            &self.max_advert_age_slots.to_le_bytes(),
            &base.model_plan,
            &base.policy,
            &(selected.len() as u64).to_le_bytes(),
        ]);
        for (b, pin) in selected.iter().zip(&pins) {
            let key_hash = pin.key_hash;
            let route = &routes[&key_hash];
            // Omit volatile load, advert timestamp and matrix-only prices.
            // Fresh heartbeats may arrive between solicitation and award.
            policy = sha256(&[
                b"dreggference/full-pass/route/v2",
                &policy,
                &b.operator,
                &b.state.identity.generation.to_le_bytes(),
                &b.state.identity.ed448_pk,
                &b.state.model.num_layers.to_le_bytes(),
                &key_hash,
                &b.payee,
                route.endpoint.as_bytes(),
            ]);
        }
        Ok((
            Roster {
                policy,
                pins,
                routes,
            },
            selected,
        ))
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
        Ok(FullPassTender::bind(
            original,
            pool_id,
            slot,
            roster.policy,
            bidders,
        ))
    }
}

impl FullPassTender {
    fn bind(
        original: Request,
        pool_id: Digest,
        invited_at: u64,
        policy: Digest,
        bidders: &[Bidder<'_>],
    ) -> Self {
        Self {
            original,
            pool_id,
            invited_at,
            request: Request { policy, ..original },
            operators: bidders.iter().map(|b| b.operator).collect(),
        }
    }

    /// Target pool for the channel spend. Scope is checked independently.
    pub fn pool_id(&self) -> Digest {
        self.pool_id
    }

    /// Buyer request before the directory and payout bindings were added.
    /// Issue a new ID before soliciting new bids.
    pub fn original(&self) -> Request {
        self.original
    }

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
        self.select(directory, bidders, slot, |pins| {
            market.award(&self.request, policy, pins, offers, slot)
        })
    }

    /// Native relay boundary. Only the ML-DSA operator identified by the
    /// enrolled advert can quote for that route and payout. Malformed and
    /// foreign frames do not count, duplicates add no capacity and distinct
    /// signed prices for one request disqualify that signer. Quotes for a
    /// new price require a new request ID. No delivery or funding implied.
    pub fn award_wire(
        &self,
        directory: &WorkerClusterDirectory,
        bidders: &[Bidder<'_>],
        slot: u64,
        market: &mut Market,
        policy: &BuyerPolicy,
        frames: &[&[u8]],
    ) -> Result<Award, AdmissionError> {
        if frames.len() > MAX_BIDS {
            return Err(MarketError::BatchLimit.into());
        }
        self.select(directory, bidders, slot, |pins| {
            market.award_wire(&self.request, policy, pins, frames, slot)
        })
    }

    fn select(
        &self,
        directory: &WorkerClusterDirectory,
        bidders: &[Bidder<'_>],
        slot: u64,
        choose: impl FnOnce(&[WorkerPin]) -> Result<Plan, MarketError>,
    ) -> Result<Award, AdmissionError> {
        if slot < self.invited_at {
            return Err(AdmissionError::SlotRegressed);
        }
        if !self
            .operators
            .iter()
            .copied()
            .eq(bidders.iter().map(|b| b.operator))
        {
            return Err(AdmissionError::BidderSetChanged);
        }
        let roster = directory.full_pass_roster(&self.original, &self.pool_id, bidders, slot)?;
        if roster.policy != self.request.policy {
            return Err(AdmissionError::RosterChanged);
        }
        let plan = choose(&roster.pins)?;
        let routes = plan
            .leases
            .iter()
            .map(|l| roster.routes[&l.key_hash].clone())
            .collect();
        Ok(Award { plan, routes })
    }
}
