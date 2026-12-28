// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two wallets on the proof vault, through the public quote and market
//! endpoints. Derive their messages locally. Verify the accounts at L1
//! after each payment, including the remaining beneficiary's commitment.
use super::*;
use panzk_zkvm::solana_squared::{
    partition_key::{Basis, MarketKey, Outcome},
    polytope_margin::{Book, Terms, settlement::{Destination, Position}},
    step::Keys,
    venue_circuit::general::{margin_plan::{Escrow, UnilateralSide}, partition, partition_feed::Anchor},
};
use solana_squared_node::{
    claims::ClaimsConfig,
    markets::{MarketsEnv, bearer::FeedSpec, margin::{Action, Order, Side}},
};

fn check(n: &Net, home: Root, vk: Root, state: Root, nonce: u64, cash: u64) {
    let proof = n.shown(&home);
    let account = proof.account.as_vk().unwrap();
    assert_eq!((account.vk, account.commitment, account.floor), (wide(&vk), wide(&state), None));
    assert_eq!((account.nonce, proof.lamports), (nonce, cash));
}

fn sign(n: &Net, keys: &Keys, order: Order, tx: Root, delta: i64) -> MarketAct {
    let owner = home_of(&keys.vk(), None, &COMMITMENT, 0);
    assert_eq!(order.owner_key, owner);
    let nonce = n.shown(&owner).nonce;
    let leg = Claim::Leg { key: owner, tx, vk: keys.vk(), commitment: COMMITMENT, before: COMMITMENT,
        nonce, slot: order.until, moves: Moves::lamports(delta) };
    let digest = leg.digest(&n.inst).unwrap();
    let quote = n.quote(json!({"venue":"margin","order":order}));
    assert_eq!(quote["message_hex"], hex_of(&digest));
    assert_eq!(quote["tx"], hex_of(&tx));
    assert_eq!(quote["lamports"], delta.to_string());
    assert_eq!(quote["proofMode"], "l1_proof");
    // Public test vectors for wallets that independently derive the
    // scope, collateral and message. No signature or private input.
    let m = n.get("/markets");
    let vector = json!({
        "instanceHex":hex_of(&n.inst), "vkHex":hex_of(&keys.vk()), "nonce":nonce.to_string(),
        "order":order, "quote":quote, "marginShape":m["marginShape"], "slot":m["slot"],
        "bearerPartitions":m["bearerPartitions"], "marginPositions":m["marginPositions"],
    });
    println!("MARGIN_PARITY {vector}");
    let signature_hex = hex::encode(keys.sign(nonce, &digest).unwrap().to_bytes());
    MarketAct::Margin { order, signature_hex }
}

#[test]
fn both_wallets_collect_joint_collateral_through_the_gateway() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("enrolled.json");
    let reporters = [1, 2, 3].map(|i| home_of(&Keys::new([i; 32]).vk(), None, &COMMITMENT, 0));
    let anchor = Anchor { time: 13, reporters };
    let spec = FeedSpec { source: 3, closes: Some(12), time: anchor.time, reporters: reporters.map(|k| hex_of(&k)) };
    std::fs::write(&path, serde_json::to_vec(&[spec]).unwrap()).unwrap();
    let n = Net::with(|o| {
        o.execution = L1ExecutionKind::in_room(step::closed::mosaic::ROOM);
        o.bearer_feeds = Some(path);
        o.provers = 1;
        o.relays = Some(0);
    });
    assert_eq!(n.status()["settled_by"], "proof");
    n.still();
    let cfg = n.m().genesis_markets.as_ref().unwrap();
    let env = MarketsEnv::of(cfg).unwrap();
    let part = env.bearer_shapes.unwrap()[1];
    let summary = n.get("/markets");
    assert!(summary["marginShape"].is_string(), "{}", summary["marginUnavailable"]);
    assert!(summary["marginUnavailable"].is_null());
    let shape = root(&summary["marginShape"]);
    let epoch_slots = cfg.claims[3].key(env.clmm, &env.chains).unwrap().epoch_slots;
    let deadline = 18;
    let markets = [3, 7].map(|cut| {
        let key = MarketKey { basis: Basis::Ranges { cuts: vec![cut] }, q: 1_000_001, opens: 12,
            rule: anchor.rule(), deadline, hall: None, epoch_slots };
        let vk = partition::registration(&key, part).unwrap().bound_vk();
        let initial = partition::State::default().commitment(&key).unwrap();
        let issuer = home_of(&vk, None, &initial, ClaimsConfig::address(3)[0]);
        let terms = json!({"feed":hex_of(&anchor.address()),"cut":cut,"q":key.q,"closes":key.opens,"deadline":deadline});
        let created = n.market(serde_json::from_value(json!({"act":"open_partition","terms":terms})).unwrap());
        assert_eq!(created["address"], hex_of(&issuer));
        check(&n, issuer, vk, initial, 0, 0);
        (issuer, key)
    });
    let wallets = [Keys::new([61; 32]), Keys::new([62; 32])];
    let [payer, claimant] = wallets.each_ref().map(|k| {
        n.act(|_| MempoolAction::CreateAccount { vk: k.vk(), commitment: COMMITMENT, number: 0, signer_pubkey_hex: None });
        home_of(&k.vk(), None, &COMMITMENT, 0)
    });
    n.deposit(&address_of(&payer), 2_000_000);
    let coef = [[-1, 0], [0, -1]];
    let pos = Position { salt: [71; 4], coef: coef.map(Vec::from).to_vec(), prompt: false,
        destinations: Some([Destination::Account(claimant), Destination::Account(payer)]) };
    let terms = markets.iter().map(|(_, key)| Terms::of(key).unwrap()).collect();
    let (posted, cert) = Book::new(terms, pos.coef.clone(), false).unwrap().solve().unwrap();
    // A low win and a high-leg failure cost 1,000,001 + 500,001.
    assert_eq!(posted, 1_500_002);
    let escrow = Escrow::new(&markets, &pos, posted, &cert).unwrap();
    let vk = escrow.key(shape).bound_vk();
    let home = home_of(&vk, None, &escrow.initial(), 0);
    let fund = Order { owner_key: payer, until: 11, action: Action::Fund {
        markets: markets.each_ref().map(|(a, _)| hex_of(a)), coef,
        claimant: hex_of(&claimant), salt: pos.salt, fee: 5_000, posted,
    }};
    let tx = tx_of(&pos.salt, &[], [home, payer].into_iter());
    let signed = sign(&n, &wallets[0], fund, tx, -1_505_002);
    let receipt = n.market(signed.clone());
    assert_eq!(receipt["home"], hex_of(&home));
    assert_eq!(receipt["savings"], "500000");
    check(&n, home, vk, escrow.funded(), 1, posted);
    check(&n, payer, wallets[0].vk(), COMMITMENT, 1, 494_998);
    n.reject(signed, "margin position already used");

    let order = |owner_key, only| Order { owner_key, until: deadline + 4,
        action: Action::Release { escrow_hex: hex_of(&home), only } };
    let claim = order(claimant, Side::Claim);
    let early = n.post("/markets/quote", &json!({"venue":"margin","order":claim})).unwrap_err();
    assert!(early.contains("has not resolved"), "{early}");
    // No reporter publishes. Advance by ordinary accepted batches only.
    while n.still().1 < deadline {
        n.act(|slot| MempoolAction::CreateAccount { vk: wallets[0].vk(), commitment: COMMITMENT,
            number: slot, signer_pubkey_hex: None });
    }
    let (release, remaining) = escrow.release_unilateral(home, &[Outcome::Failure; 2], UnilateralSide::Claimant).unwrap();
    let pickup = remaining.unwrap();
    assert_eq!((release.out_amount(), pickup.amount()), (1_000_001, 500_001));
    let signed = sign(&n, &wallets[1], claim, release.tx(), 1_000_001);
    n.market(signed.clone());
    check(&n, home, vk, pickup.before(), 2, 500_001);
    check(&n, claimant, wallets[1].vk(), COMMITMENT, 1, 1_000_001);
    check(&n, payer, wallets[0].vk(), COMMITMENT, 1, 494_998);
    n.reject(signed, "margin share already paid");
    for (issuer, key) in &markets {
        let prices = key.pays(&Outcome::Failure).unwrap();
        let after = partition::State { sets: 0, prices: Some(prices) };
        check(&n, *issuer, partition::registration(key, part).unwrap().bound_vk(), after.commitment(key).unwrap(), 1, 0);
    }
    let refund = sign(&n, &wallets[0], order(payer, Side::Refund), pickup.tx(), 500_001);
    n.market(refund.clone());
    check(&n, home, vk, escrow.closed(), 3, 0);
    check(&n, payer, wallets[0].vk(), COMMITMENT, 2, 994_999);
    check(&n, claimant, wallets[1].vk(), COMMITMENT, 1, 1_000_001);
    n.reject(refund, "margin share already paid");
    let view = n.get("/markets");
    let row = view["marginPositions"].as_array().unwrap().iter().find(|x| x["address"] == hex_of(&home)).unwrap();
    assert_eq!(row["settled"], true);
    assert_eq!(row["lockedLamports"], "0");
    assert_eq!(row["proofMode"], "l1_proof");
}
