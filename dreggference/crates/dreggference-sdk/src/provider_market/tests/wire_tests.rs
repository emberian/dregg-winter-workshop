use super::*;
#[test]
fn tender_contains_commitment_only() {
    let prompt = [11; 32];
    let nonce = [22; 32];
    let q = Request {
        id: Request::job_id(prompt, nonce),
        asset: [0; 32],
        ..request()
    };
    let wire = q.to_bytes();
    assert_eq!(wire.len(), 208);
    assert_eq!(&wire[..8], b"DRGTND01");
    assert_eq!(&wire[200..], &500u64.to_le_bytes());
    assert_eq!(Request::from_bytes(&wire), Ok(q));
    assert!(!wire.windows(32).any(|b| b == prompt || b == nonce));
    assert_ne!(q.id, Request::job_id(prompt, [23; 32]));
    for i in 0..wire.len() {
        assert!(Request::from_bytes(&wire[..i]).is_err());
    }
    let mut bad = wire;
    bad[8..40].fill(0);
    assert!(Request::from_bytes(&bad).is_err());
    let mut long = wire.to_vec();
    long.push(0);
    assert!(Request::from_bytes(&long).is_err());
}

#[test]
fn wire_award_honors_caps_independent_pins_and_conflicts() {
    let q = request();
    let a = sign(0, offer(0, 2, 5)).to_bytes();
    let b = sign(1, offer(1, 1, 5)).to_bytes();
    let mut bad = a.clone();
    let last = bad.len() - 1;
    bad[last] ^= 1;
    let fake = sign(2, offer(0, 1, 10)).to_bytes();
    let mut m = Market::default();
    assert_eq!(
        m.award_wire(
            &q,
            &policy(),
            &pins(),
            &vec![a.as_slice(); MAX_BIDS + 1],
            400
        ),
        Err(MarketError::BatchLimit)
    );
    assert_eq!(
        m.award_wire(&q, &policy(), &vec![pins()[0]; MAX_BIDDERS + 1], &[&a], 400),
        Err(MarketError::BatchLimit)
    );
    assert_eq!(
        m.award_wire(&q, &policy(), &pins(), &[&fake, &bad, &b[..2]], 400),
        Err(MarketError::NoEligibleOffer)
    );
    assert_eq!(m.awarded_ids().count(), 0);
    let plan = m
        .award_wire(&q, &policy(), &pins(), &[&fake, &bad, &b, &a, &b[..1]], 400)
        .unwrap();
    assert_eq!(plan.reserved, 15);
    assert_eq!(
        m.award_wire(&q, &policy(), &pins(), &[&a], 400),
        Err(MarketError::AlreadyAwarded)
    );
    let other = sign(0, offer(0, 1, 10)).to_bytes();
    for order in [[&a, &other, &b], [&b, &other, &a]] {
        let frames = order.map(|x| x.as_slice());
        let clean = Market::default()
            .award_wire(&q, &policy(), &pins(), &frames, 400)
            .unwrap();
        assert_eq!(clean.leases.len(), 1);
        assert_eq!(clean.leases[0].payee, pins()[1].payee);
    }
}
#[test]
fn private_proposal_round_trips_operator_signature_and_schedule() {
    let bids = [sign(0, offer(0, 2, 5)), sign(1, offer(1, 2, 5))];
    for count in [1usize, 2] {
        let plan = award(policy(), &bids[..count]);
        let mut requests = Vec::new();
        let mut receipts = Vec::new();
        for i in 0..count {
            let l = plan.leases[i];
            let terms = Pool5PayWordChannelTerms::open_from_seed(
                &[61 + i as u8; 32],
                l.ticks.into(),
                l.unit_price,
                plan.request.deadline,
                l.payee,
                plan.request.buyer,
            )
            .unwrap();
            let hold = Reservation {
                operator: [80 + i as u8; 32],
                offer: &bids[i],
                terms,
                leaf: [90 + i as u8; 32],
                activate_before: 401,
            };
            let msg = ReservationRequest::new(&plan, i, hold).unwrap();
            let wire = msg.to_bytes().unwrap();
            // Header, operator, leaf, pay root, activation slot, the bid and 84 bytes per lease.
            assert_eq!(wire.len(), 11 + 3 * 32 + 8 + 2 + bids[i].to_bytes().len() + 84 * count);
            assert!(wire.len() <= ReservationRequest::MAX_LEN);
            assert!(ReservationRequest::from_bytes(&wire[..wire.len() - 1]).is_err());
            let mut extra = wire.clone();
            extra.push(0);
            assert!(ReservationRequest::from_bytes(&extra).is_err());
            for (offset, value) in [(0, 0), (8, 0), (8, 3), (9, count as u8), (10, 255)] {
                let mut bad = wire.clone();
                bad[offset] = value;
                assert!(ReservationRequest::from_bytes(&bad).is_err());
            }
            let mut huge = wire.clone();
            let end = huge.len();
            huge[end - 16..end - 8].fill(255);
            assert!(ReservationRequest::from_bytes(&huge).is_err());
            let remote = ReservationRequest::from_bytes(&wire).unwrap();
            assert_eq!(remote.to_bytes().unwrap(), wire);
            assert_eq!(remote.plan, plan);
            assert_eq!(remote.index, i);
            assert!(remote.terms == terms);
            let digest = remote
                .plan
                .reservation_digest(remote.index, &remote.reservation(), 400)
                .unwrap();
            let sig = key(i).sign_message(&digest, RESERVATION_DOMAIN).unwrap();
            receipts.push(sig);
            requests.push(msg);
        }
        let holds: Vec<_> = requests
            .iter()
            .map(ReservationRequest::reservation)
            .collect();
        plan.verify_reservations(&holds, &receipts, 400).unwrap();
        assert!(plan.verify_reservations(&holds, &receipts, 401).is_err());
    }
}

#[test]
fn budget_rechecks_partial_awards_before_funding() {
    let plan = award(policy(), &[sign(0, offer(0, 2, 5))]);
    plan.check_budget(&policy()).unwrap();
    for invalid in [
        BuyerPolicy { cap: 9, ..policy() },
        BuyerPolicy {
            ticks: 4,
            ..policy()
        },
        BuyerPolicy {
            max_price: 1,
            ..policy()
        },
        BuyerPolicy {
            incumbent: Some(pins()[1].key_hash),
            ..policy()
        },
    ] {
        assert_eq!(plan.check_budget(&invalid), Err(MarketError::TermsMismatch));
    }
    let mut wrong = plan.clone();
    wrong.leases[0].reserved = 1;
    wrong.reserved = 1;
    assert!(wrong.check_budget(&policy()).is_err());
}

#[test]
fn preview_and_commit_share_verified_offers_without_consuming_a_declined_lot() {
    let mut market = Market::default();
    let q = request();
    let a = sign(0, offer(0, 2, 5)).to_bytes();
    let b = sign(1, offer(1, 1, 5)).to_bytes();
    let mut forged = b.clone();
    let last = forged.len() - 1;
    forged[last] ^= 1;
    let declined = market
        .prepare_wire(&q, &policy(), &pins(), &[&a, &forged], 400)
        .unwrap();
    assert_eq!(declined.plan().leases.len(), 1);
    assert!(matches!(
        pricing::preview_plan(&declined, 1024),
        Err(MarketError::NoCompleteLot { available: 5 })
    ));
    drop(declined);
    assert_eq!(market.awarded_ids().count(), 0);
    OFFER_CHECKS.with(|n| n.set(0));
    let selection = market
        .prepare_wire(&q, &policy(), &pins(), &[&forged, &a, &b], 400)
        .unwrap();
    let quote = pricing::preview_plan(&selection, 1024).unwrap();
    assert_eq!(quote.plan, *selection.plan());
    assert_eq!(quote.plan.reserved, 15);
    assert_eq!(selection.bid_bytes(), forged.len() + a.len() + b.len());
    assert_eq!(selection.bidder_count(), 3);
    let committed = selection.commit();
    assert_eq!(committed, quote.plan);
    assert!(matches!(
        market.prepare_wire(&q, &policy(), &pins(), &[&a, &b], 400),
        Err(MarketError::AlreadyAwarded)
    ));
    OFFER_CHECKS.with(|n| assert_eq!(n.get(), 3));
}

#[test]
fn a_valid_bid_can_leave_no_affordable_step() {
    let mut market = Market::default();
    let q = request();
    let p = BuyerPolicy { cap: 1, ..policy() };
    let a = sign(0, offer(0, 2, 5)).to_bytes();
    assert!(matches!(
        market.prepare_wire(&q, &p, &pins(), &[&a], 400),
        Err(MarketError::NoCompleteLot { available: 0 })
    ));
    assert_eq!(
        market.award_wire(&q, &p, &pins(), &[&a], 400),
        Err(MarketError::NoEligibleOffer)
    );
    assert_eq!(market.awarded_ids().count(), 0);
}
