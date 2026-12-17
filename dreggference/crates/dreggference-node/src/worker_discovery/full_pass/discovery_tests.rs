use super::*;
use crate::receipt_pq::ReceiptPqKey;
use dreggference_sdk::provider_market::Offer;

fn request(id: u8) -> Request {
    Request {
        id: Request::job_id([22; 32], [id; 32]),
        model_plan: [33; 32],
        policy: [44; 32],
        scope: pool5_scope(&[9; 32], &[7; 32], &[8; 32]),
        asset: [9; 32],
        buyer: [42; 32],
        deadline: 550,
    }
}

fn pin<'a>(state: &'a OperatorChainState, endpoint: &'a str, payee: u8) -> Bidder<'a> {
    Bidder {
        operator: state.identity.operator,
        endpoint,
        payee: [payee; 32],
        state,
    }
}

fn ask(key: &ReceiptPqKey, bytes: &[u8], payee: u8, price: u64) -> Vec<u8> {
    Offer {
        request: Request::from_bytes(bytes).unwrap(),
        payee: [payee; 32],
        unit_price: price,
        capacity: 3,
        ready_at: 501,
        slots_per_tick: 3,
    }
    .sign(crate::service_offer::fixture_standing(), *key.pk(), |m, c| key.sign_message(m, c))
    .unwrap()
    .to_bytes()
}

fn policy() -> BuyerPolicy {
    BuyerPolicy {
        ticks: 3,
        cap: 6,
        max_price: 2,
        incumbent: None,
        switch_cost: 0,
    }
}

#[test]
fn fresh_market_uses_pass_prices_across_real_signed_routes() {
    let mut directory = fixture::directory();
    let (a, sa, ka) = fixture::provider(1, "https://a.test", 500);
    let (b, sb, kb) = fixture::provider(2, "https://b.test", 500);
    directory.ingest_verified(&b, &sb, 500).unwrap();
    directory.ingest_verified(&a, &sa, 500).unwrap();
    let candidates = [
        pin(&sa, "https://A.test:443/", 43),
        pin(&sb, b.endpoint_url(), 44),
    ];
    let mut market = Market::default();
    let run = |id, market: &mut Market, price| {
        let invitation = directory
            .discover_full_pass(request(id), [8; 32], &candidates, 500)
            .unwrap();
        let wire = invitation.tender.request().to_bytes();
        let alpha = ask(&ka, &wire, 43, 2);
        let beta = ask(&kb, &wire, 44, price);
        let bids: [&[u8]; 4] = [&beta, &[], &alpha, &beta];
        invitation.tender.award_wire(
            &directory,
            &invitation.bidders,
            501,
            market,
            &policy(),
            &bids,
        )
    };
    // Both matrix adverts display 80. Beta quotes one token at 1, then 2.
    let cheap = run(1, &mut market, 1).unwrap();
    assert_eq!(cheap.routes[0].operator, [2; 32]);
    assert_eq!(cheap.plan.leases[0].payee, [44; 32]);
    assert_eq!(cheap.plan.reserved, 3);
    assert_eq!(
        run(1, &mut market, 2).unwrap_err(),
        AdmissionError::Market(MarketError::AlreadyAwarded)
    );
    let tied = run(2, &mut market, 2).unwrap();
    assert_eq!(tied.routes[0].endpoint, "https://a.test");
    assert_eq!(tied.plan.reserved, 6);
}

#[test]
fn invalid_adverts_and_aliases_do_not_buy_an_extra_slot() {
    use crate::worker_discovery::{tests::keys, HostedLayers, SignedWorkerAdvert};
    let mut directory = fixture::directory();
    let (a, sa, ka) = fixture::provider(1, "https://a.test", 500);
    let (alias, _, _) = fixture::provider(1, "https://alias.test", 500);
    let (b, sb, kb) = fixture::provider(2, "https://b.test", 500);
    let (collision, _, _) = fixture::provider(2, "https://A.test:443/", 500);
    let (mut bad, _, _) = fixture::provider(2, "https://bad.test", 500);
    bad.ed448_signature[0] ^= 1;
    assert!(directory.ingest_verified(&bad, &sb, 500).is_err());
    let (c, sc, kc) = fixture::provider(3, "https://partial.test", 500);
    let mut payload = c.payload.clone();
    payload.hosted_layers = HostedLayers::full_range(23);
    let partial = SignedWorkerAdvert::sign(payload, &keys(3).0, &kc).unwrap();
    let mut payload = c.payload;
    payload.endpoint_url = "https://shard.test".into();
    payload.col_shard_assignment = Some((0, 2));
    let shard = SignedWorkerAdvert::sign(payload, &keys(3).0, &kc).unwrap();
    for (ad, st) in [
        (&a, &sa),
        (&alias, &sa),
        (&b, &sb),
        (&collision, &sb),
        (&partial, &sc),
        (&shard, &sc),
    ] {
        directory.ingest_verified(ad, st, 500).unwrap();
    }
    let candidates = [
        pin(&sb, bad.endpoint_url(), 44),
        pin(&sc, partial.endpoint_url(), 45),
        pin(&sc, shard.endpoint_url(), 45),
        pin(&sa, a.endpoint_url(), 43),
        pin(&sa, alias.endpoint_url(), 45),
        pin(&sb, collision.endpoint_url(), 44),
        pin(&sb, b.endpoint_url(), 43),
        pin(&sb, b.endpoint_url(), 44),
    ];
    let inv = directory
        .discover_full_pass(request(3), [8; 32], &candidates, 500)
        .unwrap();
    assert_eq!(inv.skipped.len(), 6);
    assert_eq!(inv.bidders.len(), 2);
    let wire = inv.tender.request().to_bytes();
    let alpha = ask(&ka, &wire, 43, 1);
    let beta = ask(&kb, &wire, 44, 2);
    let mut market = Market::default();
    let mut buyer = policy();
    buyer.ticks = 6;
    buyer.cap = 12;
    let result = inv
        .tender
        .award_wire(
            &directory,
            &inv.bidders,
            501,
            &mut market,
            &buyer,
            &[&alpha, &alpha, &beta],
        )
        .unwrap();
    assert_eq!(result.plan.reserved, 9);
    assert_eq!(result.routes.len(), 2);
    assert_eq!(result.routes[1].endpoint, "https://b.test");
}

#[test]
fn wire_auction_rechecks_routes_and_refuses_price_substitution() {
    let mut directory = fixture::directory();
    let (a, sa, ka) = fixture::provider(1, "https://a.test", 500);
    let (other, _, _) = fixture::provider(1, "https://other.test", 500);
    let (b, sb, kb) = fixture::provider(2, "https://b.test", 500);
    for (ad, st) in [(&a, &sa), (&other, &sa), (&b, &sb)] {
        directory.ingest_verified(ad, st, 500).unwrap();
    }
    let roster = [
        pin(&sa, a.endpoint_url(), 43),
        pin(&sb, b.endpoint_url(), 44),
    ];
    let inv = directory
        .discover_full_pass(request(4), [8; 32], &roster, 500)
        .unwrap();
    let wire = inv.tender.request().to_bytes();
    let alpha = ask(&ka, &wire, 43, 2);
    let mut mutated = SignedOffer::from_bytes(&alpha).unwrap();
    mutated.signed.offer.unit_price = 1;
    let wrong_wallet = ask(&kb, &wire, 43, 1);
    let old_request = ask(&ka, &request(4).to_bytes(), 43, 1);
    let mut market = Market::default();
    let mut award = |bids: &[Bidder<'_>], frames: &[&[u8]]| {
        inv.tender
            .award_wire(&directory, bids, 501, &mut market, &policy(), frames)
    };
    assert_eq!(
        award(&[pin(&sa, other.endpoint_url(), 43), roster[1]], &[&alpha]).unwrap_err(),
        AdmissionError::RosterChanged
    );
    assert_eq!(
        award(&roster, &[&mutated.to_bytes(), &wrong_wallet, &old_request]).unwrap_err(),
        AdmissionError::Market(MarketError::NoEligibleOffer)
    );
    let invalid = vec![&alpha[..]; MAX_BIDS + 1];
    assert_eq!(
        award(&roster, &invalid).unwrap_err(),
        AdmissionError::Market(MarketError::BatchLimit)
    );
    // Two valid conflicting prices on A remove it. A malformed low bid
    // cannot frame B or stop it earning the work.
    let cheap = ask(&ka, &wire, 43, 1);
    let beta = ask(&kb, &wire, 44, 2);
    let plan = award(&roster, &[&alpha, &cheap, &beta, &mutated.to_bytes()]).unwrap();
    assert_eq!(plan.routes[0].operator, [2; 32]);
    assert_eq!(plan.plan.reserved, 6);
}

#[test]
fn asynchronous_discovery_prices_only_fresh_survivors_before_signing() {
    let mut directory = fixture::directory();
    directory.max_advert_age_slots = 150;
    // A is good through 501. B is good through 502 exactly.
    let (a, sa, _) = fixture::provider(1, "https://alpha.test", 351);
    let (b, sb, kb) = fixture::provider(2, "https://beta.test", 352);
    directory.ingest_verified(&a, &sa, 500).unwrap();
    directory.ingest_verified(&b, &sb, 500).unwrap();
    let roster = [
        pin(&sa, a.endpoint_url(), 43),
        pin(&sb, b.endpoint_url(), 44),
    ];
    let q = request(5);
    let pool = [8; 32];
    let mut market = Market::default();
    let initial = directory.discover_full_pass(q, pool, &roster, 500).unwrap();
    assert_eq!(initial.tender.pool_id(), pool);
    assert_eq!(initial.tender.original(), q);
    let old = ask(&kb, &initial.tender.request().to_bytes(), 44, 1);
    for wrong in [&roster[1..], &[roster[1], roster[0]][..]] {
        assert_eq!(
            initial
                .tender
                .award_wire(&directory, wrong, 501, &mut market, &policy(), &[&old])
                .unwrap_err(),
            AdmissionError::BidderSetChanged
        );
    }
    // A missed heartbeat after solicitation invalidates that particular
    // roster. The buyer cannot silently reinterpret the old signatures.
    assert_eq!(
        initial
            .tender
            .award_wire(&directory, &roster, 502, &mut market, &policy(), &[&old])
            .unwrap_err(),
        AdmissionError::Discovery(DiscoveryError::StaleSlot)
    );
    assert_eq!(market.awarded_ids().count(), 0);
    for late in [499, 550, u64::MAX] {
        assert!(directory
            .discover_full_pass_through(request(6), pool, &roster, 500, late)
            .is_err());
    }
    let fresh = directory
        .discover_full_pass_through(request(6), pool, &roster, 500, 502)
        .unwrap();
    assert_eq!(
        fresh.skipped,
        vec![(0, AdmissionError::Discovery(DiscoveryError::StaleSlot))]
    );
    assert_eq!(fresh.bidders.len(), 1);
    assert_eq!(fresh.bidders[0].operator, [2; 32]);
    assert_eq!(
        fresh
            .tender
            .award_wire(
                &directory,
                &fresh.bidders,
                502,
                &mut market,
                &policy(),
                &[&old]
            )
            .unwrap_err(),
        AdmissionError::Market(MarketError::NoEligibleOffer)
    );
    let quote = ask(&kb, &fresh.tender.request().to_bytes(), 44, 2);
    let award = fresh
        .tender
        .award_wire(
            &directory,
            &fresh.bidders,
            502,
            &mut market,
            &policy(),
            &[&quote],
        )
        .unwrap();
    assert_eq!(award.plan.reserved, 6);
    assert_eq!(award.routes[0].operator, [2; 32]);
}
