// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Local buyer policy for sequential, independently verified generation.
//!
//! A tender names one fresh job and up to two funded leases (the third
//! Pool5 output is buyer change). The buyer pins each operator's receipt
//! key and payout wallet independently of the offer relay. Signatures
//! authenticate asks, not throughput, availability or delivered inference.
//! Only the controller verifying a pass can release the next payment.
//!
//! A bid is the network's one signed offer: a `DRGOFFR1` offer
//! ([`dreggference_wire::service_offer`]) whose quote answers the tender,
//! signed by the operator's registered `ML-DSA-44` key. The market reads its
//! lot ([`Offer`]) from the signed terms and checks nothing else about it; a
//! buyer that discovers operators through the registry has checked the rest
//! of the offer against the registry accounts first.
//!
//! Keep one authoritative Market with the controller. Persist its consumed
//! IDs alongside awards. Providers must reserve their own capacity across
//! unrelated buyers. This local policy cannot enforce global exclusivity.

use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    pool5_payword::{Pool5PayWordChannelTerms, POOL5_PAYWORD_DEFAULT_MAX_STEPS},
    receipt::sha256,
    service_offer::{Quote, ServiceOffer, Settlement, SignedServiceOffer, MLDSA44_CTX},
};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    fmt,
};

#[path = "provider_market/pricing.rs"]
pub mod pricing;
#[path = "provider_market/wire.rs"]
mod wire;
#[path = "provider_market/workshop.rs"]
pub mod workshop;
pub use wire::{PreparedAward, ReservationRequest, MAX_BIDDERS, MAX_BIDS};

type Digest = [u8; 32];
const MAX: u32 = POOL5_PAYWORD_DEFAULT_MAX_STEPS as u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MarketError {
    BadRequest,
    InvalidOffer,
    InvalidPins,
    BadSignature,
    InvalidWire,
    NoEligibleOffer,
    NoCompleteLot { available: u32 },
    AlreadyAwarded,
    TermsMismatch,
    InvalidReservation,
    BatchLimit,
}

impl MarketError {
    fn for_award(self) -> Self {
        match self {
            Self::NoCompleteLot { available: 0 } => Self::NoEligibleOffer,
            other => other,
        }
    }
}

#[cfg(test)]
std::thread_local! {
    static OFFER_CHECKS: std::cell::Cell<usize> = const {std::cell::Cell::new(0)};
}

impl fmt::Display for MarketError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "inference market {self:?}")
    }
}
impl std::error::Error for MarketError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    /// Buyer-generated, one-use commitment to the job, initial head and a
    /// fresh tender nonce. Never reuse it across independent generations.
    pub id: Digest,
    pub model_plan: Digest,
    /// Includes sampling, execution regime and disclosure policy.
    pub policy: Digest,
    pub scope: Digest,
    /// The zero mint is a valid Pool5 asset (native SOL).
    pub asset: Digest,
    pub buyer: Digest,
    /// Exclusive completion slot and channel expiry.
    pub deadline: u64,
}
impl Request {
    fn valid(&self) -> bool {
        self.deadline > 0
            && ![
                self.id,
                self.model_plan,
                self.policy,
                self.scope,
                self.buyer,
            ]
            .contains(&[0; 32])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerPin {
    /// SHA-256 of the operator's ML-DSA-44 receipt key.
    pub key_hash: Digest,
    pub payee: Digest,
}

/// The lot a bid offers for one tender, as its signed `DRGOFFR1` terms state it: `capacity`
/// ticks (`max_ticks`) at `unit_price` to `payee` (`payee_owner`), from slot `ready_at` at
/// `slots_per_tick`, for the tender `request`, whose asset is the offer's Pool5 settlement's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offer {
    pub request: Request,
    pub payee: Digest,
    pub unit_price: u64,
    pub capacity: u32,
    pub ready_at: u64,
    pub slots_per_tick: u64,
}

impl Offer {
    fn validate(&self) -> Result<(), MarketError> {
        if !self.request.valid()
            || self.payee == [0; 32]
            || self.payee == self.request.buyer
            || self.capacity == 0
            || self.capacity > u32::from(u16::MAX)
            || self.unit_price == 0
            || self.slots_per_tick == 0
            || self.ready_at >= self.request.deadline
        {
            return Err(MarketError::InvalidOffer);
        }
        Ok(())
    }

    /// The lot a quoted offer states. One tick is one token.
    pub fn of(o: &ServiceOffer) -> Result<Self, MarketError> {
        let (Some(q), Settlement::SolanaPool5 { asset, .. }) = (o.quote, o.settlement) else {
            return Err(MarketError::InvalidOffer);
        };
        if o.ticks_per_token != 1 {
            return Err(MarketError::InvalidOffer);
        }
        let offer = Self {
            request: Request {
                id: q.request,
                model_plan: q.model_plan,
                policy: q.policy,
                scope: q.scope,
                asset,
                buyer: q.buyer,
                deadline: q.deadline,
            },
            payee: o.payee_owner,
            unit_price: u64::try_from(o.unit_price).map_err(|_| MarketError::InvalidOffer)?,
            capacity: u32::from(o.max_ticks),
            ready_at: q.ready_at,
            slots_per_tick: q.slots_per_tick,
        };
        offer.validate()?;
        Ok(offer)
    }

    /// The operator's standing offer `standing` (its deployment, identity, model, endpoints,
    /// Pool5 pool and validity window) as a bid of this lot: the quote, price, capacity and
    /// payee are this lot's, the asset the tender's.
    pub fn bid(self, standing: ServiceOffer) -> Result<ServiceOffer, MarketError> {
        self.validate()?;
        let Settlement::SolanaPool5 { pool, .. } = standing.settlement else {
            return Err(MarketError::InvalidOffer);
        };
        let r = self.request;
        let bid = ServiceOffer {
            settlement: Settlement::SolanaPool5 { pool, asset: r.asset },
            payee_owner: self.payee,
            unit_price: u128::from(self.unit_price),
            max_ticks: u16::try_from(self.capacity).map_err(|_| MarketError::InvalidOffer)?,
            ticks_per_token: 1,
            quote: Some(Quote {
                request: r.id,
                model_plan: r.model_plan,
                policy: r.policy,
                scope: r.scope,
                buyer: r.buyer,
                deadline: r.deadline,
                ready_at: self.ready_at,
                slots_per_tick: self.slots_per_tick,
            }),
            ..standing
        };
        if Self::of(&bid)? != self {
            return Err(MarketError::InvalidOffer);
        }
        Ok(bid)
    }

    /// Sign this lot as a bid under `standing` with the operator's `ML-DSA-44` key `pk`. The
    /// node's ReceiptPqKey supplies the signing closure; the SDK never receives the secret key.
    pub fn sign(
        self,
        standing: ServiceOffer,
        pk: [u8; MLDSA44_PK_LEN],
        sign: impl FnOnce(&[u8], &[u8]) -> Option<[u8; MLDSA44_SIG_LEN]>,
    ) -> Result<SignedOffer, MarketError> {
        let offer = self.bid(standing)?;
        let signature =
            sign(&SignedServiceOffer::message(&offer, &pk), MLDSA44_CTX).ok_or(MarketError::BadSignature)?;
        Ok(SignedOffer {
            offer: self,
            signed: SignedServiceOffer { offer, mldsa44_pk: pk, signature },
        })
    }
}

/// A bid: a signed `DRGOFFR1` offer with a quote, and the lot it states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedOffer {
    pub offer: Offer,
    pub signed: SignedServiceOffer,
}

impl SignedOffer {
    /// The `DRGOFFR1` wire bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.signed.to_bytes()
    }

    /// Strict framing only. Verify the decoded bid against the buyer's
    /// independent pins and request before assigning capacity.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MarketError> {
        let signed = SignedServiceOffer::from_bytes(bytes).map_err(|_| MarketError::InvalidWire)?;
        Ok(Self { offer: Offer::of(&signed.offer)?, signed })
    }

    /// The operator's `ML-DSA-44` key, which signs the bid and its reservation acceptances.
    pub fn pk(&self) -> &[u8; MLDSA44_PK_LEN] {
        &self.signed.mldsa44_pk
    }

    /// SHA-256 of [`Self::pk`]: what a buyer's pin and the registry identity name.
    pub fn pk_hash(&self) -> Digest {
        self.signed.mldsa44_pk_hash()
    }

    pub fn verify(&self, request: &Request, pin: WorkerPin, now: u64) -> Result<(), MarketError> {
        if Offer::of(&self.signed.offer)? != self.offer {
            return Err(MarketError::InvalidOffer);
        }
        if self.offer.request != *request || now >= request.deadline {
            return Err(MarketError::BadRequest);
        }
        if self.offer.payee != pin.payee || self.pk_hash() != pin.key_hash {
            return Err(MarketError::InvalidPins);
        }
        #[cfg(test)]
        OFFER_CHECKS.with(|count| count.set(count.get() + 1));
        self.signed.verify_signature().map_err(|_| MarketError::BadSignature)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct BuyerPolicy {
    /// Fill as much as possible, up to this many new passes.
    pub ticks: u32,
    pub cap: u64,
    pub max_price: u64,
    /// Key hash of the worker who already has the authorized prefix.
    pub incumbent: Option<Digest>,
    /// Private valuation of each switch in quote units. Never paid out.
    pub switch_cost: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lease {
    pub key_hash: Digest,
    pub payee: Digest,
    pub ticks: u32,
    pub unit_price: u64,
    pub reserved: u64,
    pub finish_by: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub request: Request,
    pub leases: Vec<Lease>,
    pub reserved: u64,
    pub switches: u32,
}
/// Signed by the operator only after holding capacity in its durable queue.
/// Both sides reconstruct these values from the award and the proposed spend.
pub const RESERVATION_DOMAIN: &[u8] = b"dreggference/full-pass/capacity/v1";
pub type Acceptance = [u8; MLDSA44_SIG_LEN];

#[derive(Clone, Copy)]
pub struct Reservation<'a> {
    pub operator: Digest,
    pub offer: &'a SignedOffer,
    pub terms: Pool5PayWordChannelTerms,
    pub leaf: Digest,
    /// Exclusive slot by which the confirmed lease must reach the operator.
    pub activate_before: u64,
}

impl Plan {
    /// Reconstruct the exact full-pass queue statement. The node separately
    /// checks operator identity and current route against the signed directory.
    pub fn reservation_digest(
        &self,
        index: usize,
        r: &Reservation<'_>,
        now: u64,
    ) -> Result<Digest, MarketError> {
        let lease = self
            .leases
            .get(index)
            .ok_or(MarketError::InvalidReservation)?;
        let ask = r.offer.offer;
        if !self.request.valid()
            || r.leaf == [0; 32]
            || r.operator == [0; 32]
            || now >= r.activate_before
            || r.activate_before > self.request.deadline
            || lease.ticks == 0
            || lease.ticks > MAX
            || lease.ticks > ask.capacity
            || lease.unit_price != ask.unit_price
            || lease.unit_price.checked_mul(u64::from(lease.ticks)) != Some(lease.reserved)
            || lease.finish_by >= self.request.deadline
        {
            return Err(MarketError::InvalidReservation);
        }
        let start = self.leases[..index]
            .last()
            .map_or(0, |l| l.finish_by)
            .max(ask.ready_at)
            .max(r.activate_before - 1);
        let duration = u64::from(lease.ticks)
            .checked_mul(ask.slots_per_tick)
            .ok_or(MarketError::InvalidReservation)?;
        if start
            .checked_add(duration)
            .is_none_or(|end| end > lease.finish_by)
        {
            return Err(MarketError::InvalidReservation);
        }
        if !self.matches_terms(lease, &r.terms) {
            return Err(MarketError::TermsMismatch);
        }
        r.offer.verify(
            &self.request,
            WorkerPin {
                key_hash: lease.key_hash,
                payee: lease.payee,
            },
            now,
        )?;
        Ok(sha256(&[
            RESERVATION_DOMAIN,
            &r.offer.to_bytes(),
            &r.operator,
            &r.terms.app_tag(),
            &r.leaf,
            &lease.finish_by.to_le_bytes(),
            &r.activate_before.to_le_bytes(),
        ]))
    }

    /// Preflight all proposed outputs together before proving the spend.
    /// Use the locally retained plan, independently pinned operators and
    /// commitments recomputed from the wallet's actual output openings.
    pub fn verify_reservations(
        &self,
        holds: &[Reservation<'_>],
        receipts: &[Acceptance],
        now: u64,
    ) -> Result<(), MarketError> {
        if holds.len() != self.leases.len() || holds.len() != receipts.len() {
            return Err(MarketError::InvalidReservation);
        }
        self.check_terms(&holds.iter().map(|h| h.terms).collect::<Vec<_>>())?;
        for (i, (r, sig)) in holds.iter().zip(receipts).enumerate() {
            if holds[..i]
                .iter()
                .any(|prev| prev.operator == r.operator || prev.leaf == r.leaf)
            {
                return Err(MarketError::InvalidReservation);
            }
            let digest = self.reservation_digest(i, r, now)?;
            if !mldsa44_verify(r.offer.pk(), &digest, RESERVATION_DOMAIN, sig) {
                return Err(MarketError::BadSignature);
            }
        }
        Ok(())
    }

    fn matches_terms(&self, l: &Lease, t: &Pool5PayWordChannelTerms) -> bool {
        t.payee_owner_root == l.payee
            && t.payer_refund_owner_root == self.request.buyer
            && t.unit_price == l.unit_price
            && t.max_ticks == u64::from(l.ticks)
            && t.expiry_slot == self.request.deadline
            && t.pay_root != [0; 32]
    }

    /// Check the channel terms in award order before committing the spend.
    /// Funding still has to bind asset, scope, amounts, openings and leaves.
    pub fn check_terms(&self, terms: &[Pool5PayWordChannelTerms]) -> Result<(), MarketError> {
        self.check_schedule()?;
        if terms.len() != self.leases.len()
            || !self
                .leases
                .iter()
                .zip(terms)
                .all(|(l, t)| self.matches_terms(l, t))
            || (terms.len() == 2 && terms[0].pay_root == terms[1].pay_root)
        {
            return Err(MarketError::TermsMismatch);
        }
        Ok(())
    }

    /// Recheck a retained award against the buyer's private spending
    /// policy before reserving or funding. Partial fills are permitted.
    /// Callers that require a complete fill must check that separately.
    /// Switch penalties affect ranking only and are never transferred.
    pub fn check_budget(&self, policy: &BuyerPolicy) -> Result<(), MarketError> {
        self.check_schedule()?;
        let switches = (self.leases.len() - 1) as u32
            + u32::from(
                policy
                    .incumbent
                    .is_some_and(|key| key != self.leases[0].key_hash),
            );
        if self.reserved > policy.cap
            || self.switches != switches
            || self.leases.iter().any(|l| l.unit_price > policy.max_price)
            || self.leases.iter().map(|l| u64::from(l.ticks)).sum::<u64>() > u64::from(policy.ticks)
        {
            return Err(MarketError::TermsMismatch);
        }
        Ok(())
    }

    fn check_schedule(&self) -> Result<(), MarketError> {
        let n = self.leases.len();
        if !self.request.valid()
            || !(1..=2).contains(&n)
            || !(n - 1..=n).contains(&(self.switches as usize))
        {
            return Err(MarketError::TermsMismatch);
        }
        let mut total = 0u64;
        let mut previous = 0;
        for (i, l) in self.leases.iter().enumerate() {
            if l.key_hash == [0; 32]
                || l.payee == [0; 32]
                || l.payee == self.request.buyer
                || l.unit_price == 0
                || !(1..=MAX).contains(&l.ticks)
                || l.unit_price.checked_mul(u64::from(l.ticks)) != Some(l.reserved)
                || l.finish_by >= self.request.deadline
                || l.finish_by.saturating_sub(previous) < u64::from(l.ticks)
                || self.leases[..i]
                    .iter()
                    .any(|a| a.key_hash == l.key_hash || a.payee == l.payee)
            {
                return Err(MarketError::TermsMismatch);
            }
            total = total
                .checked_add(l.reserved)
                .ok_or(MarketError::TermsMismatch)?;
            previous = l.finish_by;
        }
        if total != self.reserved {
            return Err(MarketError::TermsMismatch);
        }
        Ok(())
    }
}

type ScheduleRank = (Reverse<u32>, u128, u32, u64, usize, usize, Reverse<u32>);

fn schedule_rank(
    policy: &BuyerPolicy,
    i: usize,
    first: Lease,
    j: usize,
    tail: Option<Lease>,
    total: u64,
) -> ScheduleRank {
    let count = first.ticks + tail.map_or(0, |l| l.ticks);
    let switches = u32::from(policy.incumbent.is_some_and(|h| h != first.key_hash))
        + u32::from(tail.is_some());
    let cost = u128::from(total) + u128::from(switches) * u128::from(policy.switch_cost);
    let finish = tail.map_or(first.finish_by, |l| l.finish_by);
    (
        Reverse(count),
        cost,
        switches,
        finish,
        i,
        j,
        Reverse(first.ticks),
    )
}

#[derive(Default)]
pub struct Market {
    awarded: BTreeSet<Digest>,
}

impl Market {
    /// Restore from the controller's authenticated, current award log.
    /// Preserve IDs even after expiry. An ID is supplied separately from the
    /// deadline, so a fresh signature can accompany the same ID and a later deadline.
    pub fn from_awarded_ids(ids: impl IntoIterator<Item = Digest>) -> Self {
        Self {
            awarded: ids.into_iter().collect(),
        }
    }

    pub fn awarded_ids(&self) -> impl Iterator<Item = Digest> + '_ {
        self.awarded.iter().copied()
    }

    /// Buyer pin order, frozen before solicitation, resolves equal bids.
    /// Identical copies count once. Two different valid asks from one key
    /// for this same lot exclude that key, regardless of message order.
    pub fn award(
        &mut self,
        request: &Request,
        policy: &BuyerPolicy,
        pins: &[WorkerPin],
        offers: &[SignedOffer],
        now: u64,
    ) -> Result<Plan, MarketError> {
        if pins.len() > MAX_BIDDERS || offers.len() > MAX_BIDS {
            return Err(MarketError::BatchLimit);
        }
        let plan = self
            .select(request, policy, pins, offers.iter(), now)
            .map_err(MarketError::for_award)?;
        self.awarded.insert(request.id);
        Ok(plan)
    }

    // Both callers bound input count. Retain only verified terms per pinned key.
    fn eligible<T: std::borrow::Borrow<SignedOffer>>(
        &self,
        request: &Request,
        policy: &BuyerPolicy,
        pins: &[WorkerPin],
        offers: impl Iterator<Item = T>,
        now: u64,
    ) -> Result<Vec<(usize, Offer)>, MarketError> {
        if !request.valid()
            || now >= request.deadline
            || policy.ticks == 0
            || policy.cap == 0
            || policy.max_price == 0
        {
            return Err(MarketError::BadRequest);
        }
        if self.awarded.contains(&request.id) {
            return Err(MarketError::AlreadyAwarded);
        }
        let mut priorities = BTreeMap::new();
        let mut wallets = BTreeSet::new();
        for (i, pin) in pins.iter().enumerate() {
            if pin.key_hash == [0; 32]
                || pin.payee == [0; 32]
                || !wallets.insert(pin.payee)
                || priorities.insert(pin.key_hash, i).is_some()
            {
                return Err(MarketError::InvalidPins);
            }
        }
        let mut eligible = vec![None; pins.len()];
        let mut conflicts = BTreeSet::new();
        for frame in offers {
            let signed = frame.borrow();
            let Some(&i) = priorities.get(&signed.pk_hash()) else {
                continue;
            };
            if conflicts.contains(&i)
                || eligible[i] == Some(signed.offer)
                || signed.verify(request, pins[i], now).is_err()
            {
                continue;
            }
            if eligible[i].is_some() {
                conflicts.insert(i);
                eligible[i] = None;
            } else {
                eligible[i] = Some(signed.offer);
            }
        }
        let valid: Vec<_> = eligible
            .into_iter()
            .enumerate()
            .filter_map(|(i, bid)| {
                bid.filter(|o| o.unit_price <= policy.max_price)
                    .map(|o| (i, o))
            })
            .collect();
        if valid.is_empty() {
            return Err(MarketError::NoEligibleOffer);
        }
        Ok(valid)
    }
    fn select<T: std::borrow::Borrow<SignedOffer>>(
        &self,
        request: &Request,
        policy: &BuyerPolicy,
        pins: &[WorkerPin],
        offers: impl Iterator<Item = T>,
        now: u64,
    ) -> Result<Plan, MarketError> {
        let valid = self.eligible(request, policy, pins, offers, now)?;
        // Necessary conditions for any second lease. Include the first worker
        // in these lower bounds so that using them cannot exclude a feasible pair.
        let min_price = valid
            .iter()
            .map(|(_, o)| o.unit_price)
            .min()
            .ok_or(MarketError::NoEligibleOffer)?;
        let min_slots = valid.iter().map(|(_, o)| o.slots_per_tick).min().unwrap();
        // Tick and quote products are bounded by the residual allowance.
        // A slot at expiry belongs to the refund path.
        let fit = |i: usize, offer: Offer, start: u64, left: u32, budget: u64| {
            let start = start.max(offer.ready_at);
            let available = (request.deadline - 1).saturating_sub(start) / offer.slots_per_tick;
            let ticks = u64::from(left.min(MAX).min(offer.capacity))
                .min(available)
                .min(budget / offer.unit_price);
            (ticks > 0).then(|| Lease {
                key_hash: pins[i].key_hash,
                payee: offer.payee,
                ticks: ticks as u32,
                unit_price: offer.unit_price,
                reserved: ticks * offer.unit_price,
                finish_by: start + ticks * offer.slots_per_tick,
            })
        };
        let mut best = None;
        // Each first lease has at most MAX (currently 16) possible lengths.
        // At most two channel outputs beside change. Enumerate first lengths
        // and both orderings. Given the first lease, filling the second to
        // its feasible maximum dominates any shorter second lease.
        for &(i, a) in &valid {
            let Some(first) = fit(i, a, now, policy.ticks, policy.cap) else {
                continue;
            };
            for ticks in 1..=first.ticks {
                let mut head = first;
                head.ticks = ticks;
                head.reserved = u64::from(ticks) * a.unit_price;
                head.finish_by = now.max(a.ready_at) + u64::from(ticks) * a.slots_per_tick;
                let mut consider = |j: usize, tail: Option<Lease>| {
                    let reserved = head.reserved + tail.map_or(0, |l| l.reserved);
                    let rank = schedule_rank(policy, i, head, j, tail, reserved);
                    let switches = rank.2;
                    if best
                        .as_ref()
                        .is_none_or(|&(prior, _, _, _, _)| rank < prior)
                    {
                        best = Some((rank, head, tail, reserved, switches));
                    }
                };
                consider(usize::MAX, None);
                // In particular, a one-token request now needs one linear scan.
                // A later head costs more and finishes later. Its standalone
                // plan can still win, so skip only the second-worker search.
                if ticks == policy.ticks
                    || policy.cap - head.reserved < min_price
                    || request.deadline - head.finish_by <= min_slots
                {
                    continue;
                }
                for &(j, b) in &valid {
                    if i == j {
                        continue;
                    }
                    if let Some(tail) = fit(
                        j,
                        b,
                        head.finish_by,
                        policy.ticks - ticks,
                        policy.cap - head.reserved,
                    ) {
                        consider(j, Some(tail));
                    }
                }
            }
        }
        let (_, head, tail, reserved, switches) =
            best.ok_or(MarketError::NoCompleteLot { available: 0 })?;
        Ok(Plan {
            request: *request,
            leases: std::iter::once(head).chain(tail).collect(),
            reserved,
            switches,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_node::receipt_pq::ReceiptPqKey;
    use std::sync::OnceLock;

    mod wire_tests;

    /// Every bid of these tests is made under this standing offer: the deployment's program
    /// `[1; 32]`, cluster `[2; 32]` and pool `[3; 32]`, one session endpoint.
    pub(super) fn standing() -> ServiceOffer {
        let mut endpoints = Vec::new();
        dreggference_wire::operator_endpoint::push_entry(
            &mut endpoints,
            dreggference_wire::operator_endpoint::kind::SESSION,
            b"wss://operator.example/market",
        )
        .unwrap();
        ServiceOffer {
            program_id: [1; 32],
            cluster_genesis: [2; 32],
            operator: [5; 32],
            model_id: 1,
            model_root: [6; 32],
            model_sha256: [7; 32],
            endpoints,
            settlement: Settlement::SolanaPool5 { pool: [3; 32], asset: [0; 32] },
            payee_owner: [8; 32],
            unit_price: 1,
            max_ticks: 1,
            ticks_per_token: 1,
            worker_ed448_pk: [9; 57],
            issued_unix_s: 1_800_000_000,
            expires_unix_s: 1_800_000_060,
            quote: None,
        }
    }

    fn request() -> Request {
        Request {
            id: [1; 32],
            model_plan: [2; 32],
            policy: [3; 32],
            scope: [4; 32],
            asset: [9; 32],
            buyer: [42; 32],
            deadline: 500,
        }
    }

    fn policy() -> BuyerPolicy {
        BuyerPolicy {
            ticks: 10,
            cap: 20,
            max_price: 2,
            incumbent: None,
            switch_cost: 0,
        }
    }

    fn key(i: usize) -> &'static ReceiptPqKey {
        static KEYS: OnceLock<[ReceiptPqKey; 3]> = OnceLock::new();
        &KEYS.get_or_init(|| [51, 52, 53].map(|id| ReceiptPqKey::from_xi(&[id; 32])))[i]
    }

    fn pins() -> [WorkerPin; 3] {
        [0, 1, 2].map(|i| WorkerPin {
            key_hash: key(i).pk_hash(),
            payee: [43 + i as u8; 32],
        })
    }

    fn offer(i: usize, price: u64, capacity: u32) -> Offer {
        Offer {
            request: request(),
            payee: pins()[i].payee,
            unit_price: price,
            capacity,
            ready_at: 400,
            slots_per_tick: 1,
        }
    }

    fn sign(i: usize, offer: Offer) -> SignedOffer {
        offer
            .sign(standing(), *key(i).pk(), |m, c| key(i).sign_message(m, c))
            .unwrap()
    }

    fn award(p: BuyerPolicy, bids: &[SignedOffer]) -> Plan {
        Market::default()
            .award(&request(), &p, &pins(), bids, 400)
            .unwrap()
    }

    #[test]
    fn only_current_complete_reservations_for_the_awarded_spend() {
        let bids = [sign(0, offer(0, 2, 5)), sign(1, offer(1, 2, 5))];
        let plan = award(policy(), &bids);
        let holds = [0usize, 1].map(|i| {
            let l = plan.leases[i];
            let terms = Pool5PayWordChannelTerms::open_from_seed(
                &[60 + i as u8; 32],
                l.ticks.into(),
                l.unit_price,
                plan.request.deadline,
                l.payee,
                plan.request.buyer,
            )
            .unwrap();
            Reservation {
                operator: [70 + i as u8; 32],
                offer: &bids[i],
                terms,
                leaf: terms
                    .channel_note(
                        plan.request.asset,
                        l.reserved,
                        &[10 + i as u8; 32],
                        [12; 24],
                    )
                    .commitment(),
                activate_before: 401,
            }
        });
        let signatures = [0usize, 1].map(|i| {
            let digest = plan.reservation_digest(i, &holds[i], 400).unwrap();
            key(i).sign_message(&digest, RESERVATION_DOMAIN).unwrap()
        });
        plan.verify_reservations(&holds, &signatures, 400).unwrap();
        assert!(plan.verify_reservations(&holds, &signatures, 401).is_err());
        assert!(plan
            .verify_reservations(&holds, &signatures[..1], 400)
            .is_err());
        assert!(plan
            .verify_reservations(&holds[..1], &signatures[..1], 400)
            .is_err());
        let mut reversed = signatures;
        reversed.reverse();
        assert!(plan.verify_reservations(&holds, &reversed, 400).is_err());
        let mut wrong = plan.clone();
        wrong.request.scope[0] ^= 1;
        assert!(wrong.verify_reservations(&holds, &signatures, 400).is_err());
        let mut wrong = plan.clone();
        wrong.reserved -= 1;
        assert!(wrong.verify_reservations(&holds, &signatures, 400).is_err());
        let mut wrong = plan.clone();
        wrong.leases[1].finish_by -= 1;
        assert!(wrong.reservation_digest(1, &holds[1], 400).is_err());
        for change in 0..8 {
            let mut bad = holds;
            match change {
                0 => bad[1].leaf[0] ^= 1,
                1 => bad[1].operator[0] ^= 1,
                2 => bad[1].terms.unit_price += 1,
                3 => bad[1].terms.pay_root[0] ^= 1,
                4 => bad[1].terms.payee_owner_root = holds[0].terms.payee_owner_root,
                5 => bad[1].offer = &bids[0],
                6 => bad[1].leaf = holds[0].leaf,
                _ => bad[1].activate_before += 1,
            }
            assert!(
                plan.verify_reservations(&bad, &signatures, 400).is_err(),
                "change {change}"
            );
        }
    }

    #[test]
    fn exact_wire_scope_and_operator_pins() {
        let bid = sign(0, offer(0, 2, 5));
        let wire = bid.to_bytes();
        assert!(wire.starts_with(b"DRGOFFR1"));
        let decoded = SignedOffer::from_bytes(&wire).unwrap();
        assert_eq!(decoded, bid);
        let pin = pins()[0];
        decoded.verify(&request(), pin, 400).unwrap();
        assert!(decoded.verify(&request(), pin, 500).is_err());
        let mut extra = wire.to_vec();
        extra.push(0);
        assert!(SignedOffer::from_bytes(&extra).is_err());
        assert!(SignedOffer::from_bytes(&wire[..wire.len() - 1]).is_err());
        // A change anywhere in the signed body, the public key or the signature.
        for byte in (0..wire.len()).step_by(37).chain([wire.len() - 1]) {
            let mut altered = wire.clone();
            altered[byte] ^= 1;
            assert!(SignedOffer::from_bytes(&altered)
                .and_then(|b| b.verify(&request(), pin, 400))
                .is_err());
        }
        let mut other = bid.offer;
        other.request.policy = [99; 32];
        assert!(sign(0, other).verify(&request(), pin, 400).is_err());
        // A valid operator signature cannot redirect its pinned payout.
        let redirected = sign(0, offer(1, 1, 5));
        assert!(redirected.verify(&request(), pin, 400).is_err());
        assert!(redirected.verify(&request(), pins()[1], 400).is_err());
    }

    #[test]
    fn split_under_one_cap_and_reject_reuse() {
        let mut market = Market::default();
        let q = request();
        let p = policy();
        let pins = pins();
        let a = sign(0, offer(0, 2, 5));
        let b = sign(
            1,
            Offer {
                ready_at: 405,
                ..offer(1, 2, 5)
            },
        );
        let bids = [b.clone(), a.clone(), a.clone()];
        assert_eq!(
            market.award(&q, &p, &pins[..1], &bids[..1], 400),
            Err(MarketError::NoEligibleOffer)
        );
        // A rejected eligibility check must not burn a tender.
        let plan = market.award(&q, &p, &pins, &bids, 400).unwrap();
        assert_eq!(plan, award(p, &[a.clone(), b.clone()]));
        assert_eq!(
            (plan.reserved, plan.switches, plan.leases.len()),
            (20, 1, 2)
        );
        assert_eq!(plan.leases[0].key_hash, pins[0].key_hash);
        assert_eq!(plan.leases[1].finish_by, 410);
        assert_eq!(
            market.award(&q, &p, &pins, &bids, 400),
            Err(MarketError::AlreadyAwarded)
        );
        let mut restored = Market::from_awarded_ids(market.awarded_ids());
        assert_eq!(
            restored.award(&q, &p, &pins, &bids, 401),
            Err(MarketError::AlreadyAwarded)
        );
        let mut terms = plan
            .leases
            .iter()
            .enumerate()
            .map(|(i, l)| {
                Pool5PayWordChannelTerms::open_from_seed(
                    &[78 + i as u8; 32],
                    u64::from(l.ticks),
                    l.unit_price,
                    q.deadline,
                    l.payee,
                    q.buyer,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        plan.check_terms(&terms).unwrap();
        terms.reverse();
        assert!(plan.check_terms(&terms).is_err());
        terms.reverse();
        terms[1].pay_root = terms[0].pay_root;
        assert!(plan.check_terms(&terms).is_err());

        let only_a = award(p, &[a.clone(), a.clone()]);
        assert_eq!((only_a.leases.len(), only_a.reserved), (1, 10));
        let conflict = sign(0, offer(0, 1, 16));
        let fallback = award(p, &[a, conflict, b]);
        assert_eq!(fallback.leases.len(), 1);
        assert_eq!(fallback.leases[0].key_hash, pins[1].key_hash);
        let alias = WorkerPin {
            payee: pins[0].payee,
            ..pins[1]
        };
        assert_eq!(
            Market::default().award(&q, &p, &[pins[0], alias], &bids, 400),
            Err(MarketError::InvalidPins)
        );
    }

    #[test]
    fn continuity_ties_and_sequential_deadline() {
        let a = sign(0, offer(0, 2, 10));
        let b = sign(1, offer(1, 2, 10));
        assert_eq!(
            award(policy(), &[b, a.clone()]).leases[0].payee,
            pins()[0].payee
        );
        let bids = [a, sign(1, offer(1, 1, 10))];
        let sticky = BuyerPolicy {
            ticks: 3,
            incumbent: Some(pins()[0].key_hash),
            switch_cost: 4,
            ..policy()
        };
        let keep = award(sticky, &bids);
        assert_eq!((keep.reserved, keep.switches), (6, 0));
        let change = award(BuyerPolicy { ticks: 6, ..sticky }, &bids);
        assert_eq!((change.reserved, change.switches), (6, 1)); // penalty is private
                                                                // Each candidate separately fits five ticks. In sequence, ten ticks
                                                                // would finish exactly at expiry. The second reservation must shrink.
        let limited = [0, 1].map(|i| {
            sign(
                i,
                Offer {
                    slots_per_tick: 10,
                    ..offer(i, 2, 5)
                },
            )
        });
        let plan = award(policy(), &limited);
        assert_eq!((plan.reserved, plan.leases[1].finish_by), (18, 490));
        let budget = award(
            BuyerPolicy {
                cap: 13,
                ..policy()
            },
            &limited,
        );
        assert_eq!(budget.reserved, 12);
    }

    #[test]
    fn expired_id_cannot_be_reissued_with_a_new_deadline_after_restore() {
        let mut original = Market::default();
        let q = request();
        original
            .award(&q, &policy(), &pins(), &[sign(0, offer(0, 2, 5))], 400)
            .unwrap();
        let mut resumed = Market::from_awarded_ids(original.awarded_ids());
        assert_eq!(
            resumed.award(&q, &policy(), &pins(), &[], 500),
            Err(MarketError::BadRequest)
        );
        let later = Request { deadline: 600, ..q };
        let renewed = [sign(
            0,
            Offer {
                request: later,
                ready_at: 500,
                ..offer(0, 2, 5)
            },
        )];
        // An independent controller accepts the new signature and window.
        assert!(Market::default()
            .award(&later, &policy(), &pins(), &renewed, 500)
            .is_ok());
        assert_eq!(
            resumed.award(&later, &policy(), &pins(), &renewed, 500),
            Err(MarketError::AlreadyAwarded)
        );
        assert_eq!(resumed.awarded_ids().collect::<Vec<_>>(), vec![q.id]);
    }

    #[test]
    fn paired_search_respects_registered_tick_bound_and_strict_tail_deadline() {
        assert_eq!(
            MAX, 16,
            "review award search bound if registered channel size changes"
        );
        let abundant = [0, 1].map(|i| sign(i, offer(i, 1, u32::from(u16::MAX))));
        let all = award(
            BuyerPolicy {
                ticks: u32::MAX,
                cap: u64::MAX,
                ..policy()
            },
            &abundant,
        );
        assert_eq!(all.leases.len(), 2);
        assert_eq!(all.reserved, 32);
        assert!(all.leases.iter().all(|l| l.ticks == MAX));
        let one = award(
            BuyerPolicy {
                ticks: 1,
                ..policy()
            },
            &abundant,
        );
        assert_eq!((one.leases.len(), one.reserved), (1, 1));
        // With exactly enough budget, the final slot before expiry is usable.
        // Spending one extra slot would put the second tick at expiry.
        for (slots, count) in [(49, 2), (50, 1)] {
            let asks = [0, 1].map(|i| {
                sign(
                    i,
                    Offer {
                        slots_per_tick: if i == 0 { 50 } else { slots },
                        ..offer(i, 2, 1)
                    },
                )
            });
            let plan = award(
                BuyerPolicy {
                    ticks: 2,
                    cap: 4,
                    ..policy()
                },
                &asks,
            );
            assert_eq!(plan.leases.len(), count);
        }
    }

    #[test]
    fn extreme_prices_and_slots_do_not_wrap() {
        let p = BuyerPolicy {
            ticks: u32::MAX,
            cap: u64::MAX,
            max_price: u64::MAX,
            incumbent: Some(pins()[2].key_hash),
            switch_cost: u64::MAX,
        };
        let huge = sign(1, offer(1, u64::MAX, u32::from(u16::MAX)));
        let late = sign(
            0,
            Offer {
                slots_per_tick: u64::MAX,
                ..offer(0, 1, 16)
            },
        );
        let plan = award(p, &[late, huge]);
        assert_eq!((plan.reserved, plan.leases[0].ticks), (u64::MAX, 1));
        let abundant = award(p, &[sign(0, offer(0, 1, u32::from(u16::MAX)))]);
        assert_eq!(abundant.leases[0].ticks, MAX);
    }
}
