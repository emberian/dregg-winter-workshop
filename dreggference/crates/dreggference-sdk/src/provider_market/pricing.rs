// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Read-only estimates for a complete lot of verified passes. All amounts
//! use the tender asset's base units. A worker price, a buyer's external
//! expenses and private switching preferences are three separate quantities.
//! No estimate holds capacity, consumes a tender or authorizes a payment.
use super::{
    Acceptance, BuyerPolicy, Lease, Market, MarketError, Plan, Request, ReservationRequest,
    SignedOffer, WorkerPin, MAX, MAX_BIDDERS, MAX_BIDS,
};
use std::num::NonZeroU64;

fn transfer_charge(bytes: u64, quote_per_mib: u64) -> u128 {
    (u128::from(bytes) * u128::from(quote_per_mib)).div_ceil(1 << 20)
}

/// Minimum whole quote units per paid pass for a worker to cover this
/// lease. Include setup and collection in fixed_quote, compute in
/// per_tick_quote, and total metered traffic in bytes. Round up once for
/// traffic and once for a uniform unit price. Reject unrepresentable leases.
pub fn break_even(
    ticks: u32,
    fixed_quote: u64,
    per_tick_quote: u64,
    bytes: u64,
    quote_per_mib: u64,
) -> Result<u64, MarketError> {
    if !(1..=MAX).contains(&ticks) {
        return Err(MarketError::BadRequest);
    }
    let n = u128::from(ticks);
    let total = u128::from(fixed_quote)
        + u128::from(per_tick_quote) * n
        + transfer_charge(bytes, quote_per_mib);
    let price = total.div_ceil(n);
    if price * n > u128::from(u64::MAX) {
        return Err(MarketError::BadRequest);
    }
    Ok(price as u64)
}

/// Buyer estimates for one independently selected model and guarantee.
/// Use the exact model plan and policy digests from the retained job.
/// Exclude time and costs the operator already includes in the signed bid.
#[derive(Debug, Clone, Copy)]
pub struct Budget {
    pub model_plan: [u8; 32],
    pub policy: [u8; 32],
    /// Reservation plus external expenses must fit this second cap.
    pub total_cap: u64,
    /// Funding delay, incurred once before either worker can start.
    pub funding_slots: u64,
    /// Additional setup time for each selected worker.
    pub setup_slots: u64,
    /// Reserve this many slots before the exclusive channel expiry.
    pub claim_slots: u64,
    /// External setup and settlement allowance for each selected worker.
    pub fixed_quote_per_lease: u64,
    /// Bound on response payload per pass, including its proof.
    pub response_bytes_per_tick: u64,
    /// Payload tariff in base units per 1,048,576 bytes.
    pub quote_per_mib: u64,
    /// None for local transfer or timing already included in the ask.
    pub bytes_per_slot: Option<NonZeroU64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Estimate {
    /// Proposed schedule. Verify operator holds separately before funding.
    pub plan: Plan,
    pub ticks: u32,
    pub finish_by: u64,
    pub response_bytes: u64,
    /// Requests, received frames, maximum hold messages and acceptances.
    /// Excludes retries, private wallet data and transport framing.
    pub negotiation_bytes: u64,
    pub fixed_quote: u64,
    /// Response traffic only, rounded up separately per lease.
    pub transfer_quote: u64,
    /// Includes reservations, fixed expenses and response traffic. The
    /// buyer's private switching preference only affects selection.
    pub total_quote: u64,
}

/// Local free-transport preview. The caller has already chosen this
/// request's guarantees. Use Budget::estimate_wire for additional costs.
pub fn preflight(
    request: &Request,
    policy: &BuyerPolicy,
    pins: &[WorkerPin],
    frames: &[&[u8]],
    now: u64,
    max_response_bytes: u64,
) -> Result<Estimate, MarketError> {
    let mut market = Market::default();
    let award = market.prepare_wire(request, policy, pins, frames, now)?;
    preview_plan(&award, max_response_bytes)
}

/// Inspect an already verified local award before deciding whether to
/// commit it. Dropping the prepared award consumes no tender or capacity.
pub fn preview_plan(
    award: &super::PreparedAward<'_>,
    max_response_bytes: u64,
) -> Result<Estimate, MarketError> {
    describe(
        award.plan().clone(),
        award.policy(),
        award.bidder_count(),
        award.bid_bytes(),
        max_response_bytes,
        0,
        0,
    )
}

fn describe(
    plan: Plan,
    policy: &BuyerPolicy,
    bidder_count: usize,
    bid_bytes: usize,
    bytes_per_tick: u64,
    fixed_quote: u64,
    transfer_quote: u64,
) -> Result<Estimate, MarketError> {
    if bytes_per_tick == 0 {
        return Err(MarketError::BadRequest);
    }
    plan.check_budget(policy)?;
    let ticks = plan.leases.iter().map(|l| l.ticks).sum::<u32>();
    if ticks != policy.ticks {
        return Err(MarketError::NoCompleteLot { available: ticks });
    }
    let negotiation_bytes = bidder_count
        .checked_mul(Request::LEN)
        .and_then(|n| n.checked_add(bid_bytes))
        .and_then(|n| {
            n.checked_add(
                plan.leases.len()
                    * (ReservationRequest::MAX_LEN + std::mem::size_of::<Acceptance>()),
            )
        })
        .ok_or(MarketError::BadRequest)? as u64;
    Ok(Estimate {
        ticks,
        finish_by: plan
            .leases
            .last()
            .ok_or(MarketError::NoEligibleOffer)?
            .finish_by,
        response_bytes: bytes_per_tick
            .checked_mul(ticks.into())
            .ok_or(MarketError::BadRequest)?,
        negotiation_bytes,
        fixed_quote,
        transfer_quote,
        total_quote: plan
            .reserved
            .checked_add(fixed_quote)
            .and_then(|v| v.checked_add(transfer_quote))
            .ok_or(MarketError::BadRequest)?,
        plan,
    })
}

impl Budget {
    /// For a valid market that cannot fill the lot, NoCompleteLot reports
    /// the maximum feasible tick count. NoEligibleOffer means no bid passed
    /// the signed terms, price and identity filters.
    ///
    /// Compare one worker with every ordered two-worker split of the same
    /// complete lot. The signed roster checks match Market::award_wire.
    /// Costs, timing and guarantee pins are local inputs. An authoritative
    /// Market must still check award history and approve the selected plan.
    pub fn estimate_wire(
        &self,
        request: &Request,
        policy: &BuyerPolicy,
        pins: &[WorkerPin],
        frames: &[&[u8]],
        now: u64,
    ) -> Result<Estimate, MarketError> {
        if pins.len() > MAX_BIDDERS || frames.len() > MAX_BIDS {
            return Err(MarketError::BatchLimit);
        }
        if (self.policy, self.model_plan) != (request.policy, request.model_plan)
            || self.response_bytes_per_tick == 0
            || self.total_cap == 0
        {
            return Err(MarketError::BadRequest);
        }
        let valid = Market::default().eligible(
            request,
            policy,
            pins,
            frames
                .iter()
                .filter_map(|b| SignedOffer::from_bytes(b).ok()),
            now,
        )?;
        let empty = MarketError::NoCompleteLot { available: 0 };
        let bid_bytes = frames
            .iter()
            .try_fold(0usize, |n, frame| n.checked_add(frame.len()))
            .ok_or(MarketError::BadRequest)?;
        let transfer_slots = self
            .bytes_per_slot
            .map_or(0, |rate| self.response_bytes_per_tick.div_ceil(rate.get()));
        let start = now.checked_add(self.funding_slots).ok_or(empty)?;
        let deadline = request
            .deadline
            .checked_sub(self.claim_slots)
            .ok_or(empty)?;
        let lease = |i: usize, ask: super::Offer, ticks: u32, start: u64| -> Option<Lease> {
            if ticks > MAX || ticks > ask.capacity {
                return None;
            }
            let duration = ask
                .slots_per_tick
                .checked_add(transfer_slots)?
                .checked_mul(ticks.into())?;
            let finish_by = start
                .max(ask.ready_at)
                .checked_add(self.setup_slots)?
                .checked_add(duration)?;
            if finish_by >= deadline {
                return None;
            }
            Some(Lease {
                key_hash: pins[i].key_hash,
                payee: ask.payee,
                ticks,
                unit_price: ask.unit_price,
                reserved: ask.unit_price.checked_mul(ticks.into())?,
                finish_by,
            })
        };
        // For fixed first length and operator pair, the longest feasible
        // suffix dominates every shorter one. Both the time and the two
        // budget constraints are monotone, even with per-lease rounding.
        self.response_bytes_per_tick
            .checked_mul(policy.ticks.min(MAX * 2).into())
            .ok_or(MarketError::BadRequest)?;
        let traffic = |ticks: u32| {
            transfer_charge(
                u64::from(ticks) * self.response_bytes_per_tick,
                self.quote_per_mib,
            )
        };
        let mut best = None;
        for &(i, ask) in &valid {
            for first in 1..=policy.ticks.min(MAX).min(ask.capacity) {
                let Some(head) = lease(i, ask, first, start) else {
                    break;
                };
                let base = traffic(first);
                let costs = |tail: Option<Lease>| {
                    let reserved = head.reserved.checked_add(tail.map_or(0, |l| l.reserved))?;
                    let fixed =
                        u128::from(self.fixed_quote_per_lease) * (1 + u128::from(tail.is_some()));
                    let transfer = base + tail.map_or(0, |l| traffic(l.ticks));
                    let total = u128::from(reserved) + fixed + transfer;
                    (reserved <= policy.cap && total <= u128::from(self.total_cap)).then_some((
                        reserved,
                        fixed as u64,
                        transfer as u64,
                        total as u64,
                    ))
                };
                let Some(one) = costs(None) else {
                    break;
                };
                let mut consider = |j, tail, (reserved, fixed, transfer, total)| {
                    let rank = super::schedule_rank(policy, i, head, j, tail, total);
                    if best
                        .as_ref()
                        .is_none_or(|&(prev, _, _, _, _, _)| rank < prev)
                    {
                        best = Some((rank, head, tail, reserved, fixed, transfer));
                    }
                };
                consider(usize::MAX, None, one);
                if first == policy.ticks {
                    continue;
                }
                for &(j, b) in &valid {
                    if i == j {
                        continue;
                    }
                    let mut upper = (policy.ticks - first).min(b.capacity).min(MAX);
                    let mut lower = 0;
                    let mut winner = None;
                    while lower < upper {
                        let ticks = lower + (upper - lower).div_ceil(2);
                        if let Some((tail, price)) = lease(j, b, ticks, head.finish_by)
                            .and_then(|l| costs(Some(l)).map(|price| (l, price)))
                        {
                            winner = Some((tail, price));
                            lower = ticks;
                        } else {
                            upper = ticks - 1;
                        }
                    }
                    if let Some((tail, price)) = winner {
                        consider(j, Some(tail), price);
                    }
                }
            }
        }
        let (rank, head, tail, reserved, fixed_quote, transfer_quote) = best.ok_or(empty)?;
        let plan = Plan {
            request: *request,
            leases: std::iter::once(head).chain(tail).collect(),
            reserved,
            switches: rank.2,
        };
        describe(
            plan,
            policy,
            pins.len(),
            bid_bytes,
            self.response_bytes_per_tick,
            fixed_quote,
            transfer_quote,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::super::Offer;
    use super::*;
    use dreggference_node::receipt_pq::ReceiptPqKey;

    struct Roster {
        request: Request,
        pins: Vec<WorkerPin>,
        frames: Vec<Vec<u8>>,
    }

    impl Roster {
        fn new(asks: &[(u64, u32, u64, u64)]) -> Self {
            let request = Request {
                id: [1; 32],
                model_plan: [2; 32],
                policy: [3; 32],
                scope: [4; 32],
                asset: [0; 32],
                buyer: [5; 32],
                deadline: 500,
            };
            let mut pins = vec![];
            let mut frames = vec![];
            for (i, &(unit_price, capacity, ready_at, slots_per_tick)) in asks.iter().enumerate() {
                let key = ReceiptPqKey::from_xi(&[31 + i as u8; 32]);
                let payee = [61 + i as u8; 32];
                pins.push(WorkerPin {
                    key_hash: key.pk_hash(),
                    payee,
                });
                frames.push(
                    Offer {
                        request,
                        payee,
                        unit_price,
                        capacity,
                        ready_at,
                        slots_per_tick,
                    }
                    .sign(super::super::tests::standing(), *key.pk(), |m, c| key.sign_message(m, c))
                    .unwrap()
                    .to_bytes(),
                );
            }
            Self {
                request,
                pins,
                frames,
            }
        }

        fn wire(&self) -> Vec<&[u8]> {
            self.frames.iter().rev().map(|f| f.as_slice()).collect()
        }
        fn costs(&self) -> Budget {
            Budget {
                model_plan: self.request.model_plan,
                policy: self.request.policy,
                total_cap: 100,
                funding_slots: 3,
                setup_slots: 2,
                claim_slots: 4,
                fixed_quote_per_lease: 2,
                response_bytes_per_tick: 1 << 19,
                quote_per_mib: 1,
                bytes_per_slot: NonZeroU64::new(1 << 18),
            }
        }
    }
    fn buyer(ticks: u32) -> BuyerPolicy {
        BuyerPolicy {
            ticks,
            cap: 100,
            max_price: 10,
            incumbent: None,
            switch_cost: 0,
        }
    }

    #[test]
    fn break_even_is_minimal_and_payable() {
        for ticks in 1..=MAX {
            for bytes in [0, 1, (1 << 20) - 1, 1 << 20, (1 << 20) + 1, 3 << 20] {
                for tariff in [0, 1, 3] {
                    let needed = (3 + 2 * u64::from(ticks)) * (1 << 20) + bytes * tariff;
                    let brute = (0..100u64)
                        .find(|p| p * u64::from(ticks) * (1 << 20) >= needed)
                        .unwrap();
                    assert_eq!(break_even(ticks, 3, 2, bytes, tariff), Ok(brute));
                }
            }
        }
        assert_eq!(break_even(2, 1, 0, 2 << 20, 1), Ok(2));
        assert_eq!(break_even(1, 0, 0, 0, 0), Ok(0));
        for bad in [0, MAX + 1] {
            assert!(break_even(bad, 0, 0, 0, 0).is_err());
        }
        assert!(break_even(2, u64::MAX, 0, 0, 0).is_err());
        assert!(break_even(1, 0, 0, u64::MAX, u64::MAX).is_err());
    }

    #[test]
    fn partial_supply_is_visible_without_implicitly_awarding_it() {
        let r = Roster::new(&[(1, 4, 400, 1)]);
        let q = buyer(10);
        let mut market = Market::default();
        let partial = Err(MarketError::NoCompleteLot { available: 4 });
        let award = market
            .prepare_wire(&r.request, &q, &r.pins, &r.wire(), 400)
            .unwrap();
        assert_eq!(preview_plan(&award, 2048), partial);
        drop(award);
        assert_eq!(market.awarded_ids().count(), 0);
        assert_eq!(
            r.costs()
                .estimate_wire(&r.request, &q, &r.pins, &r.wire(), 400),
            partial
        );
        assert_eq!(
            preflight(&r.request, &q, &r.pins, &[], 400, 2048),
            Err(MarketError::NoEligibleOffer)
        );
        let mut capped = buyer(4);
        capped.cap = 3;
        assert_eq!(
            preflight(&r.request, &capped, &r.pins, &r.wire(), 400, 2048),
            Err(MarketError::NoCompleteLot { available: 3 })
        );
        let accepted = market
            .prepare_wire(&r.request, &buyer(4), &r.pins, &r.wire(), 400)
            .unwrap();
        let checked = preview_plan(&accepted, 2048).unwrap();
        assert_eq!(accepted.commit(), checked.plan);
        assert_eq!(market.awarded_ids().count(), 1);
    }

    #[test]
    fn weighted_schedule_matches_authoritative_selector_without_extra_costs() {
        let mut state = 9u64;
        let mut draw = |n| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) % n
        };
        for _ in 0..64 {
            let asks: Vec<_> = (0..3)
                .map(|_| {
                    (
                        1 + draw(5),
                        1 + draw(20) as u32,
                        400 + draw(20),
                        1 + draw(7),
                    )
                })
                .collect();
            let r = Roster::new(&asks);
            let q = BuyerPolicy {
                ticks: 1 + draw(38) as u32,
                cap: 1 + draw(70),
                max_price: 1 + draw(5),
                incumbent: r.pins.get(draw(4) as usize).map(|p| p.key_hash),
                switch_cost: draw(13),
            };
            let now = 400 + draw(98);
            let budget = Budget {
                total_cap: q.cap,
                funding_slots: 0,
                claim_slots: 0,
                setup_slots: 0,
                fixed_quote_per_lease: 0,
                quote_per_mib: 0,
                bytes_per_slot: None,
                ..r.costs()
            };
            assert_eq!(
                budget.estimate_wire(&r.request, &q, &r.pins, &r.wire(), now),
                preflight(
                    &r.request,
                    &q,
                    &r.pins,
                    &r.wire(),
                    now,
                    budget.response_bytes_per_tick
                ),
                "roster={asks:?} now={now} policy={q:?}"
            );
        }
    }

    #[test]
    fn free_transport_matches_complete_awards() {
        let r = Roster::new(&[(2, 5, 400, 2), (1, 3, 402, 1), (3, 12, 400, 1)]);
        for ticks in [1, 2, 5, 8, 11, 16, 18] {
            for now in [400, 492, 499] {
                let mut policy = buyer(ticks);
                policy.incumbent = Some(r.pins[2].key_hash);
                policy.switch_cost = 2;
                let forecast = preflight(&r.request, &policy, &r.pins, &r.wire(), now, 1234);
                let actual =
                    Market::default().award_wire(&r.request, &policy, &r.pins, &r.wire(), now);
                match actual {
                    Ok(plan) if plan.leases.iter().map(|l| l.ticks).sum::<u32>() == ticks => {
                        let got = forecast.unwrap();
                        assert_eq!(got.total_quote, plan.reserved);
                        assert_eq!(got.response_bytes, u64::from(ticks) * 1234);
                        assert_eq!(got.plan, plan);
                    }
                    Ok(plan) => assert_eq!(
                        forecast,
                        Err(MarketError::NoCompleteLot {
                            available: plan.leases.iter().map(|l| l.ticks).sum()
                        })
                    ),
                    Err(MarketError::NoEligibleOffer) => {
                        assert_eq!(forecast, Err(MarketError::NoCompleteLot { available: 0 }))
                    }
                    Err(e) => panic!("unexpected error {e:?}"),
                }
            }
        }
    }

    #[test]
    fn setup_and_bandwidth_change_which_complete_lot_fits() {
        // Two cheap two-tick leases or one more expensive four-tick lease.
        let r = Roster::new(&[(1, 2, 400, 1), (1, 2, 400, 1), (2, 4, 400, 1)]);
        let q = buyer(4);
        let preview =
            |c: Budget, now: u64| c.estimate_wire(&r.request, &q, &r.pins, &r.wire(), now);
        let mut c = r.costs();
        let two = preview(c, 400).unwrap();
        assert_eq!(
            (
                two.plan.leases.len(),
                two.plan.reserved,
                two.fixed_quote,
                two.transfer_quote,
                two.total_quote
            ),
            (2, 4, 4, 2, 10)
        );
        assert_eq!(two.finish_by, 419);
        c.fixed_quote_per_lease = 5;
        let one = preview(c, 400).unwrap();
        assert_eq!(
            (
                one.plan.leases.len(),
                one.plan.reserved,
                one.total_quote,
                one.finish_by
            ),
            (1, 8, 15, 417)
        );
        c.total_cap = 14;
        assert_eq!(
            preview(c, 400),
            Err(MarketError::NoCompleteLot { available: 3 })
        );
        c = r.costs();
        assert_eq!(preview(c, 478).unwrap().plan.leases.len(), 1);
        assert_eq!(
            preview(c, 479),
            Err(MarketError::NoCompleteLot { available: 3 })
        );
        c.quote_per_mib = 0;
        c.bytes_per_slot = None;
        assert!(preview(c, 479).is_ok());
        c.setup_slots = u64::MAX;
        assert_eq!(
            preview(c, 400),
            Err(MarketError::NoCompleteLot { available: 0 })
        );
        c = r.costs();
        c.policy[0] ^= 1;
        assert_eq!(preview(c, 400), Err(MarketError::BadRequest));
        c = r.costs();
        c.model_plan[0] ^= 1;
        assert_eq!(preview(c, 400), Err(MarketError::BadRequest));
    }

    #[test]
    fn preflight_does_not_spend_or_trust_substituted_asks() {
        let mut r = Roster::new(&[(2, 5, 400, 1), (2, 5, 400, 1)]);
        let q = buyer(10);
        let preview = |r: &Roster| preflight(&r.request, &q, &r.pins, &r.wire(), 400, 1 << 20);
        let a = preview(&r).unwrap();
        assert_eq!(preview(&r).unwrap(), a);
        assert_eq!(
            a.negotiation_bytes,
            2 * (Request::LEN
                + r.frames[0].len()
                + ReservationRequest::MAX_LEN
                + std::mem::size_of::<Acceptance>()) as u64
        );
        let last = r.frames[0].len() - 1;
        r.frames[0][last] ^= 1;
        assert_eq!(
            preview(&r),
            Err(MarketError::NoCompleteLot { available: 5 })
        );
        assert_eq!(
            preflight(
                &r.request,
                &q,
                &r.pins,
                &vec![&[][..]; MAX_BIDS + 1],
                400,
                1
            ),
            Err(MarketError::BatchLimit)
        );
    }
}
