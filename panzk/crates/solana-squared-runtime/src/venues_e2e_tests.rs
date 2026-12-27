// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end node integration tests for keyless `ScoringDealer` (Q62 hull + NURBS),
//! `DarkLadder` (LP tap-in/tap-out, reversible sweep, and residual FlowCurve clearing),
//! and `PolytopeMarginCert` (+ `bands4.slbc` ZK cover proof).

use super::tests::{Net, User};
use super::*;
use crate::book::DeskState;
use crate::claims::{Act, DealerConfig, Payer, Shape, endpoint_view, key_dealer_states};
use crate::outcomes::{Asks, Reads, Watch};
use crate::wire::MempoolAction;
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::scoring_dealer::{DealerKey, ScoringDealerState, dealer_commitment};

const SOL: u64 = 1_000_000_000;
const FEE: u64 = 500;

fn setup_user(n: &mut Net, seed: u8, lamports: u64, tokens: u64) -> User {
    let u = User(SigningKey::from_bytes(&[seed; 32]));
    n.batch(&[(address_of(&u.at(0)), lamports)], vec![u.create()]);
    if tokens > 0 {
        let e = n.e().clone();
        let house_acc = holding(&e.house, 0);
        let salt = [seed as u64, 0x706B, n.state.seq, 1];
        let tx = tx_of(&salt, &[], [house_acc, u.at(0)].into_iter());
        let next = n.next();
        let house_sig = {
            let d = leg_message(&n.member.inst, &next, tx, house_acc, &e.house, Moves { lamports: 0, asset: e.asset, amount: -(tokens as i64) }).unwrap();
            hex::encode(n.sequencer.house.as_ref().unwrap().sign(&d).to_bytes())
        };
        let receiver_sig = u.sign(&leg_message(
            &n.member.inst, &next, tx, u.at(0), &u.pk(), Moves { lamports: 0, asset: e.asset, amount: tokens as i64 },
        ).unwrap());
        let transfer = MempoolAction::TransferOrExit {
            salt,
            from: house_acc,
            from_new_commitment: PLAIN,
            to: Some(u.at(0)),
            to_new_commitment: Some(PLAIN),
            to_new_vk: None,
            exit_recipient_hex: None,
            lamports: 0,
            asset: e.asset,
            token_amount: tokens,
            fee: 0,
            auth_hex: format!("{house_sig},{receiver_sig}"),
            signer_pubkey_hex: Some(format!("{},{}", hex::encode(e.house), u.hex())),
        };
        let a = n.batch(&[], vec![transfer]);
        assert!(a.results[0].is_ok(), "funding tokens failed: {:?}", a.results);
    }
    u
}

/// Keyless Q62 Hull `ScoringDealer`:
/// - genesis `"A forecast of the price"` (`Basis::Knots`) and `"Where the price ends"` (`Basis::Ranges`)
///   expose live Q62 hull quotes, Carathéodory atoms, and NURBS density on both `GET /markets` and `GET /claims`;
/// - `Act::DealerTrade` trades directly against the keyless dealer with ZERO operator `"house"` key;
/// - `Act::SeedDealer` permissionlessly seeds a new keyless `ScoringDealer` on a non-dealer claims market;
/// - sequencer == member headers, `DeskState` round-trip, and `Proof::ScoringDealer` wire + `stripped()` verification all pass.
#[test]
fn keyless_scoring_dealer_trades_and_exposes_hull_nurbs_view_without_operator_key() {
    use panzk_zkvm::solana_squared::scoring_dealer::{Q62_ONE, dealer_leg_sub_asset};

    let mut n = Net::new();
    let alice = setup_user(&mut n, 0x51, 50 * SOL, 0);
    // Strip the operator's house signing key completely from both sequencer and member!
    n.sequencer.house = None;
    n.member.house = None;

    // 1. Inspect `GET /markets` and `GET /claims` views for genesis keyless dealers.
    let mview = view(&n.member, &n.state);
    let cview = endpoint_view(&n.member, &n.state.ledger, n.m(), n.slot());
    let claims_arr = cview["claims"].as_array().expect("GET /claims claims array");
    assert_eq!(mview["claims"], cview["claims"], "GET /markets and GET /claims expose matching claims views");

    let forecast_entry = claims_arr
        .iter()
        .find(|v| v["name"] == "A forecast of the price")
        .expect("genesis Basis::Knots forecast market");
    let dealer_json = &forecast_entry["dealer"];
    assert_eq!(dealer_json["keyless"], json!(true));
    assert_eq!(dealer_json["dutchBookFree"], json!(true));
    assert!(dealer_json["stateCount"].as_u64().unwrap() >= 2);
    assert!(!dealer_json["pricesQ62"].as_array().unwrap().is_empty());
    assert!(!dealer_json["hullAtoms"].as_array().unwrap().is_empty());
    assert!(!dealer_json["nurbsDensity"].as_array().unwrap().is_empty(), "Basis::Knots dealer exposes live NURBS density");

    let market_hex = forecast_entry["of"]["address"].as_str().unwrap().to_string();
    let market_key = key_of(&decode_hex_exact("market", &market_hex).unwrap());
    let legs = n.m().claims[&market_key].market.key.basis.legs();
    let mut receive = vec![0u64; legs];
    // The dealer receives claims. Use an amount above the quote's integer rounding.
    receive[0] = 1_000_000;
    let deliver = vec![0u64; legs];

    // 2. Quote via `MarketQuote::ScoringDealer`.
    let q = quote(&n.member, &n.state, &MarketQuote::ScoringDealer { address: market_hex.clone(), receive: receive.clone(), deliver: deliver.clone() }).unwrap();
    assert_eq!(q["current"]["dutchBookFree"], json!(true));
    let net_into_dealer: i128 = q["netLamportsIntoDealer"].as_str().unwrap().parse().unwrap();
    assert!(net_into_dealer < 0, "the dealer pays for the claims it receives: {q}");
    assert_eq!(net_into_dealer, q["fee"].as_str().unwrap().parse::<i128>().unwrap() - q["debit"].as_str().unwrap().parse::<i128>().unwrap());

    // 3. Sign the actual bearer changes: Alice cannot collect this payout without the claims.
    let before = n.m().claims[&market_key].dealer.as_ref().unwrap().clone();
    let dealer_addr = before.address;
    assert_eq!(n.has(&dealer_addr, NATIVE)[0], before.state.cash);
    assert_eq!(balance(&n.state.ledger, dealer_addr, 0, alice.at(0)), 0);
    let sell = authorize(&n, &alice, Act::DealerTrade {
        market: market_key, receive, deliver, max_cost: None, min_payout: Some((-net_into_dealer) as u64),
        salt: [0xD1, 0xD2, 0xD3, 1], payer: account_payer(&alice), fee: FEE,
    });
    let why = n.refused(sell);
    assert!(why.contains("invalid bearer balance"), "{why}");
    assert_eq!(n.m().claims[&market_key].dealer.as_ref().unwrap(), &before);

    // Tampering with persisted `ScoringDealer` state fails `DeskState::from_bytes`.
    let mut tampered = n.state.clone();
    tampered.markets.as_mut().unwrap().claims.get_mut(&market_key).unwrap().dealer.as_mut().unwrap().state.cash += 1;
    assert!(DeskState::from_bytes(&n.member, &tampered.to_bytes()).is_err());

    // 4. Permissionlessly seed a new keyless `ScoringDealer` on `"Whether SOL falls by a tenth"` (starts without a dealer).
    // The binary market has two pure outcomes and an even split on failure.
    let binary = claims_arr
        .iter()
        .find(|v| v["name"] == "Whether SOL falls by a tenth")
        .expect("genesis non-dealer market");
    assert!(binary["dealer"].is_null());
    let address = binary["of"]["address"].as_str().unwrap();
    let market = key_of(&decode_hex_exact("market", address).unwrap());
    let cfg = DealerConfig { subsidy: 5_000_000, b: 256, kappa_bps: 30, kappa_prime_bps: 15 };
    let (states, _, _) = key_dealer_states(&n.m().claims[&market].market.key).unwrap();
    let half = Q62_ONE / 2;
    assert_eq!(states, [vec![Q62_ONE, 0], vec![0, Q62_ONE], vec![half, half]]);
    let empty = ScoringDealerState {
        b: cfg.b, cash: 0, inventory: vec![0; 2], states, kappa_bps: cfg.kappa_bps, kappa_prime_bps: cfg.kappa_prime_bps,
    };
    let vk = vk_of(&VkDesc::ScoringDealer(DealerKey::of(market, &empty, 0)));
    let home = home_of(&vk, None, &short(&dealer_commitment(&empty)), 0);
    let salt = [0xD1, 0xD2, 0xD3, 2];
    let tx = tx_of(&salt, &[], [alice.at(0), home].into_iter());
    let seed = |n: &Net, subsidy: u64| {
        let pays = Moves::lamports(-((subsidy + FEE) as i64));
        let msg = leg_message(&n.member.inst, &n.next(), tx, alice.at(0), &alice.pk(), pays).unwrap();
        let payer = Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex: alice.sign(&msg) };
        MarketAct::Claims { of: Act::SeedDealer { market, config: DealerConfig { subsidy, ..cfg.clone() }, salt, payer, fee: FEE } }
    };
    let required = empty.subsidy().unwrap();
    let why = n.refused(seed(&n, required - 1));
    assert!(why.contains("insolvent after funding"), "{why}");
    assert!(n.state.ledger.get(&home).is_none());
    let wallet = n.has(&alice.at(0), NATIVE)[0];
    let seeded = n.act(vec![seed(&n, cfg.subsidy)]);
    let funded = n.m().claims[&market].dealer.as_ref().unwrap();
    let cash = i128::from(cfg.subsidy);
    assert_eq!(funded.address, home);
    assert_eq!(funded.state, ScoringDealerState { cash, ..empty });
    assert_eq!(n.has(&home, NATIVE)[0], cash);
    assert_eq!(n.has(&alice.at(0), NATIVE)[0], wallet - cash - i128::from(FEE));
    assert_eq!(seeded[0]["keyless"], json!(true));
    assert_eq!(seeded[0]["cash"], cash.to_string());
    assert_eq!(seeded[0]["subsidy"], dec(required));
    assert_eq!(seeded[0]["potential"], (cash - i128::from(required)).to_string());
    assert_eq!(seeded[0]["proofMode"], "circuit_checked");

    // At zero inventory the first state gets the spare Q62 unit. The odd
    // failure weight splits in half, leaving both marginals half a unit off
    // (`pricesQ62Exact == false`), while the convex-hull marginals stay
    // strictly within < 1 ULP and sum to Q62_ONE (`dutchBookFree == true`).
    let one = u128::from(Q62_ONE);
    let mass = one * one;
    assert_eq!(seeded[0]["hullMass"], dec(Q62_ONE));
    assert_eq!(seeded[0]["hullNumeratorsQ62"], json!([((mass + one) / 2).to_string(), ((mass - one) / 2).to_string()]));
    assert_eq!(seeded[0]["pricesQ62"], json!([dec(half), dec(half)]));
    assert_eq!(seeded[0]["pricesQ62Exact"], json!(false));
    assert_eq!(seeded[0]["dutchBookFree"], json!(true));

    // A malformed payoff row (sum != Q62_ONE) must report dutchBookFree=false and drop to unproved.
    let mut bad_dealer = funded.clone();
    bad_dealer.state.states[0][0] -= 1;
    let bad_view = bad_dealer.view(&n.member, &n.state.ledger);
    assert_eq!(bad_view["dutchBookFree"], json!(false));
    assert_eq!(bad_view["pricesQ62Exact"], json!(false));
    assert_eq!(bad_view["proofMode"], "unproved");

    // 5. Buy the first leg directly against the newly seeded keyless dealer.
    let units = 6 * cfg.b;
    let receive = vec![0, 0];
    let deliver = vec![units, 0];
    let q = quote(&n.member, &n.state, &MarketQuote::ScoringDealer {
        address: address.into(), receive: receive.clone(), deliver: deliver.clone(),
    }).unwrap();
    assert_eq!(q["current"], seeded[0]);
    let cost: u64 = q["netLamportsIntoDealer"].as_str().unwrap().parse().unwrap();
    let fee: u64 = q["fee"].as_str().unwrap().parse().unwrap();
    assert_eq!(fee, units * (cfg.kappa_bps + cfg.kappa_prime_bps) / 10_000);
    assert!(cost > fee && fee > 0);
    assert_eq!(i128::from(cost), i128::from(fee) - q["debit"].as_str().unwrap().parse::<i128>().unwrap());
    let salt = [0xD1, 0xD2, 0xD3, 3];
    let order = |payer| Act::DealerTrade {
        market, receive: receive.clone(), deliver: deliver.clone(), max_cost: Some(cost), min_payout: None, salt, payer, fee: FEE,
    };
    let buy = authorize(&n, &alice, order(account_payer(&alice)));
    let mut capped = buy.clone();
    let MarketAct::Claims { of: Act::DealerTrade { max_cost, .. } } = &mut capped else { unreachable!() };
    *max_cost = Some(cost - 1);
    let why = n.refused(capped);
    assert!(why.contains("exceeds max_cost"), "{why}");
    // On a fill that can execute, neither a cash-only signature nor one
    // treating the claim as an ordinary token authorizes the bearer change.
    let mut rights = panzk_zkvm::solana_squared::step::StepRightsBook::default();
    rights.issue(home, 0, alice.at(0), units as i64).unwrap();
    let tx = tx_of(&salt, &[], [alice.at(0), home].into_iter().chain(rights.keys()));
    let payment = Moves::lamports(-((cost + FEE) as i64));
    let claim = dealer_leg_sub_asset(&wide(&home), 0);
    for moves in [payment, Moves { asset: claim, amount: units as i64, ..payment }] {
        let msg = leg_message(&n.member.inst, &n.next(), tx, alice.at(0), &alice.pk(), moves).unwrap();
        let payer = Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex: alice.sign(&msg) };
        let why = n.refused(MarketAct::Claims { of: order(payer) });
        assert!(why.contains("bearer's signature"), "{why}");
    }
    let before_trade = n.has(&alice.at(0), NATIVE)[0];
    let filled = n.act(vec![buy]);
    let dealer = n.m().claims[&market].dealer.as_ref().unwrap();
    assert_eq!(n.has(&alice.at(0), NATIVE)[0], before_trade - i128::from(cost + FEE));
    assert_eq!(n.has(&home, NATIVE)[0], cash + i128::from(cost));
    assert_eq!(dealer.state.cash + i128::from(units), n.has(&home, NATIVE)[0]);
    assert_eq!(dealer.state.inventory, [0, units]);
    assert_eq!(dealer.fees_collected, fee);
    assert_eq!(dealer.state.potential().unwrap(), cash - i128::from(required) + i128::from(fee));
    assert_eq!(balance(&n.state.ledger, home, 0, alice.at(0)), units as i64);
    assert_eq!(balance(&n.state.ledger, home, 0, home), -(units as i64));

    // State inventories [0, 6b, 3b] give exponential weights 64 : 1 : 8; the failure weight is now even.
    let failure = 1 + 8 * (one - 3) / 73;
    assert_eq!(failure % 2, 0);
    let second = 1 + (one - 3) / 73 + failure / 2;
    let live = &filled[0]["view"];
    assert_eq!(live["pricesQ62"], json!([(one - second).to_string(), second.to_string()]));
    assert_eq!(live["hullNumeratorsQ62"], json!([((one - second) * one).to_string(), (second * one).to_string()]));
    assert_eq!(live["pricesQ62Exact"], json!(true));
    assert_eq!(live["dutchBookFree"], json!(true));
    let claims = endpoint_view(&n.member, &n.state.ledger, n.m(), n.slot());
    let published = claims["claims"].as_array().unwrap().iter().find(|v| v["of"]["address"] == address).unwrap();
    assert_eq!(&published["dealer"], live);
}

/// `DarkLadder` tap-in (`PostBin`), reversible sweep (`Sweep` + `PrefixOptimalCert`),
/// LP-signed tap-out (`TapOut` + unsigned/wrong-signer refusal), live `GET /markets` depth view,
/// and residual FlowCurve ask clearing (`clear_dark_ladder_for_flow_ask`).
#[test]
fn dark_ladder_post_sweep_tap_out_and_flow_curve_residual_clearing() {
    let mut n = Net::new();
    let lot_size = n.e().dark_ladder_key.lot_size;
    let lp = setup_user(&mut n, 0x61, 20 * SOL, 10 * lot_size);
    let trader = setup_user(&mut n, 0x62, 20 * SOL, 10 * lot_size);
    let asset = n.e().asset;
    let dl_addr = n.e().dark_ladder;

    // 1. Genesis `GET /markets` exposes live `darkLadder` depth with 4 base-backed bins at cursor 0.
    let mv = view(&n.member, &n.state);
    assert_eq!(mv["darkLadder"]["backed"], json!(true));
    assert_eq!(mv["darkLadder"]["cursor"], json!(0));
    assert_eq!(mv["darkLadder"]["totalLots"], json!(4));
    assert_eq!(mv["darkLadder"]["baseLots"], json!("4"));
    assert_eq!(mv["darkLadder"]["quoteLamports"], json!("0"));
    assert_eq!(mv["darkLadder"]["bins"].as_array().unwrap().len(), 4);

    // 2. LP posts 2 base-backed lots at a price above existing bins.
    let top_price = n.m().dark_ladder.book.last().unwrap().price + 1_000;
    let post_salt = [0xAA, 1, 0, 0];
    let post_tx = tx_of(&post_salt, &[], [lp.at(0), dl_addr].into_iter());
    let post_sig = {
        let next = n.next();
        let d = leg_message(
            &n.member.inst,
            &next,
            post_tx,
            lp.at(0),
            &lp.pk(),
            Moves { lamports: -(FEE as i64), asset, amount: -((2 * lot_size) as i64) },
        )
        .unwrap();
        lp.sign(&d)
    };
    let posted = n.act(vec![MarketAct::DarkLadderPost {
        owner_key: lp.at(0),
        signer_pubkey_hex: lp.hex(),
        price: top_price,
        lots: 2,
        salt: post_salt,
        fee: FEE,
        signature_hex: post_sig,
    }]);
    assert_eq!(posted[0]["postedLots"], json!("2"));
    assert_eq!(posted[0]["totalLots"], json!(6));
    assert_eq!(n.m().dark_ladder.book.len(), 6);

    // 3. Quote and execute a reversible `DarkLadderSweep` of +2 lots (buys 2 base lots).
    let q = quote(&n.member, &n.state, &MarketQuote::DarkLadder { delta_lots: 2 }).unwrap();
    assert_eq!(q["certValid"], json!(true));
    let quote_cost: u64 = q["netQuoteIntoVault"].as_str().unwrap().parse().unwrap();
    let sweep_salt = [0xAA, 2, 0, 0];
    let sweep_tx = tx_of(&sweep_salt, &[], [trader.at(0), dl_addr].into_iter());
    let sweep_sig = {
        let next = n.next();
        let d = leg_message(
            &n.member.inst,
            &next,
            sweep_tx,
            trader.at(0),
            &trader.pk(),
            Moves { lamports: -((quote_cost + FEE) as i64), asset, amount: (2 * lot_size) as i64 },
        )
        .unwrap();
        trader.sign(&d)
    };
    let swept = n.act(vec![MarketAct::DarkLadderSweep {
        owner_key: trader.at(0),
        signer_pubkey_hex: trader.hex(),
        delta_lots: 2,
        max_quote: Some(quote_cost),
        min_quote: None,
        salt: sweep_salt,
        fee: FEE,
        signature_hex: sweep_sig,
    }]);
    assert_eq!(swept[0]["cursorAfter"], json!(2));
    assert_eq!(swept[0]["certValid"], json!(true));
    assert_eq!(view(&n.member, &n.state)["darkLadder"]["proofMode"], "circuit_checked");
    assert_eq!(n.m().dark_ladder.cursor, 2);
    assert_eq!(n.m().dark_ladder.quote_y, quote_cost);
    assert!(n.m().dark_ladder.is_backed());

    // 4. Residual FlowCurve ask clearing (`clear_dark_ladder_for_flow_ask`): both buy-base and sell-base asks clear cleanly.
    let buy_ask = Ask { sell: false, amount: n.m().dark_ladder.book[2].price + 123, least: lot_size };
    let (after_buy, paid_tokens, surplus_fee, buy_leg, buy_res) =
        clear_dark_ladder_for_flow_ask(n.e(), &n.m().dark_ladder, buy_ask).expect("dark ladder clears buy flow ask");
    assert_eq!(paid_tokens, lot_size);
    assert_eq!(surplus_fee, 123);
    assert_eq!(after_buy.cursor, 3);
    assert!(after_buy.is_backed() && buy_res.cert.verify(&after_buy.book));
    assert!(buy_leg.step().is_ok());

    let sell_ask = Ask { sell: true, amount: lot_size, least: 1 };
    let (after_sell, paid_lamports, sell_fee, sell_leg, sell_res) =
        clear_dark_ladder_for_flow_ask(n.e(), &n.m().dark_ladder, sell_ask).expect("dark ladder clears sell flow ask");
    assert!(paid_lamports > 0 && sell_fee == 0 && after_sell.cursor == 1);
    assert!(after_sell.is_backed() && sell_res.cert.verify(&after_sell.book));
    assert!(sell_leg.step().is_ok());

    // 5. LP tap-out: wrong LP signature is REFUSED; genuine LP signature succeeds and returns exact base tokens.
    let tap_salt = [0xAA, 3, 0, 0];
    let dl_key = n.e().dark_ladder_key;
    let tap_leg = DarkLadderLeg {
        key: dl_key,
        before: n.m().dark_ladder.clone(),
        action: DarkLadderMove::TapOut { owner: lp.pk(), price: None },
        signature: None,
    };
    let (after_tap, l_d, t_d, _) = tap_leg.step().unwrap();
    assert_eq!((l_d, t_d), (0, -((2 * lot_size) as i128)), "LP's open top-price lots exit as base tokens");
    let tap_tx = tx_of(&tap_salt, &[], [dl_addr, lp.at(0)].into_iter());
    let dl_vk = vk_of(&VkDesc::DarkLadder(dl_key));
    let dl_nonce = n.state.ledger.get(&dl_addr).unwrap().as_vk().unwrap().nonce;
    let dl_claim_digest = Claim::Leg {
        tx: tap_tx,
        key: dl_addr,
        commitment: short(&vault_commitment(&after_tap)),
        moves: Moves { lamports: l_d as i64, asset, amount: t_d as i64 },
        before: short(&vault_commitment(&n.m().dark_ladder)),
        vk: dl_vk,
        nonce: dl_nonce,
        slot: n.slot(),
    }
    .digest(&n.member.inst)
    .unwrap();
    let dl_claim_digest = wide(&dl_claim_digest);
    let acct_sig = {
        let next = n.next();
        let d = leg_message(
            &n.member.inst,
            &next,
            tap_tx,
            lp.at(0),
            &lp.pk(),
            Moves { lamports: -(l_d as i64) - FEE as i64, asset, amount: -(t_d as i64) },
        )
        .unwrap();
        lp.sign(&d)
    };
    let bad_tap = MarketAct::DarkLadderTapOut {
        owner_key: lp.at(0),
        signer_pubkey_hex: lp.hex(),
        price: None,
        salt: tap_salt,
        fee: FEE,
        lp_signature_hex: trader.sign(&dl_claim_digest),
        account_signature_hex: acct_sig.clone(),
    };
    assert!(n.refused(bad_tap).contains("signature"));

    let good_tap = MarketAct::DarkLadderTapOut {
        owner_key: lp.at(0),
        signer_pubkey_hex: lp.hex(),
        price: None,
        salt: tap_salt,
        fee: FEE,
        lp_signature_hex: lp.sign(&dl_claim_digest),
        account_signature_hex: acct_sig,
    };
    let tapped = n.act(vec![good_tap]);
    assert_eq!(tapped[0]["tokensOut"], json!((2 * lot_size).to_string()));
    assert_eq!(tapped[0]["quoteOut"], json!("0"));
    assert_eq!(n.m().dark_ladder.book.len(), 4);
    assert!(n.m().dark_ladder.book.iter().all(|l| l.owner != lp.pk()));
    assert!(n.m().dark_ladder.is_backed());
}

/// Cross-market `PolytopeMarginCert` + `bands4.slbc` ZK proof:
/// - opens 4 neighbouring range markets on the same feed (`cuts: [100,200], [200,300], [300,400], [400,500]`);
/// - quotes `MarketQuote::PortfolioMargin { prove_bands: true, .. }`, verifying `posted < separableCollateral`
///   and `bands4Proven == true`;
/// - submits `claims::Act::PolytopeCover` into a live batch, exposing it on `GET /claims` and `GET /markets`;
/// - refuses tampered `cert_hex`, under-posted collateral, and tampered `bands_proof_hex`.
#[test]
fn polytope_margin_cert_and_bands4_accepted_and_tampering_refused() {
    let mut n = Net::new();
    let alice = setup_user(&mut n, 0x71, 20 * SOL, 0);
    let from = n.slot() + 4;
    let watch = Watch { from, every: 1, count: 1, asks: Asks::Last };
    let q_val = 1_000_000u64;

    // Open 4 disjoint neighbouring band markets on the same feed & watch window.
    let mut mkts = Vec::new();
    for (i, cuts) in [[100u64, 200], [200, 300], [300, 400], [400, 500]].into_iter().enumerate() {
        let cfg = ClaimsConfig {
            name: format!("Band {i}"),
            reads: Reads::TokensForSol,
            shape: Shape::Ranges { cuts: cuts.to_vec() },
            legs: vec!["Below".into(), "In".into(), "Above".into()],
            q: q_val,
            watch,
            given: None,
            rule_hex: None,
            deadline: from + 60,
            dealer: None,
        };
        let res = n.act(vec![MarketAct::Claims { of: Act::Open { of: cfg } }]);
        let addr: [u8; 32] = decode_hex_exact("address_hex", res[0]["address_hex"].as_str().unwrap()).unwrap();
        mkts.push(key_of(&addr));
    }

    // One middle band pays q. Each of the other three markets may independently fail.
    let middle_failure = (2 * q_val) / 3 - q_val / 3;
    let expected = q_val + 3 * middle_failure;
    let expected_savings = 4 * q_val - expected;
    let coef = vec![vec![0i64, -1, 0]; 4];
    let salt = [0xB4, 0xB5, 0xB6, 1];
    let quoted = quote(
        &n.member,
        &n.state,
        &MarketQuote::PortfolioMargin { markets: mkts.clone(), coef: coef.clone(), prompt: false, salt, prove_bands: true, destinations: None },
    )
    .unwrap();
    let posted: u64 = quoted["posted"].as_str().unwrap().parse().unwrap();
    let separable: u64 = quoted["separableCollateral"].as_str().unwrap().parse().unwrap();
    let savings: u64 = quoted["savings"].as_str().unwrap().parse().unwrap();
    assert_eq!((posted, separable, savings), (expected, 4 * q_val, expected_savings));
    assert_eq!(quoted["bands4Proven"], json!(true));
    let cert_hex = quoted["certHex"].as_str().unwrap().to_string();
    // Check the full linear system against the visible live markets, then
    // change only the amount, the portfolio order, or one proof byte.
    {
        use panzk_zkvm::solana_squared::{
            polytope_margin::{Terms, PolytopeMarginCert, settlement::Position},
            venue_circuit::general::quote as margin_quote,
        };
        let position = Position { salt, coef: coef.clone(), prompt: false, destinations: None };
        let cert = PolytopeMarginCert::from_bytes(&hex::decode(&cert_hex).unwrap()).unwrap();
        let mut named: Vec<_> = mkts.iter().map(|at| {
            let h = &n.state.markets.as_ref().unwrap().claims[at];
            (*at,Terms::of(&h.market.key).unwrap())
        }).collect();
        let proof = &quoted["marginProof"];
        assert_eq!(proof["facets"], json!(cert.weights.len()));
        let mut bytes = hex::decode(proof["proofHex"].as_str().unwrap()).unwrap();
        let verify = |at: &[_], amount, b: &[u8]| margin_quote::verify(&n.member.inst, at, &position, amount, &cert, b);
        verify(&named, posted, &bytes).unwrap();
        assert!(verify(&named, posted - 1, &bytes).is_err());
        assert!(verify(&named, posted + 1, &bytes).is_err());
        named.swap(0,1);
        assert!(verify(&named, posted, &bytes).is_err());
        named.swap(0,1);
        bytes[0] ^= 1;
        assert!(verify(&named, posted, &bytes).is_err());
    }
    let bands_proof_hex = quoted["bandsProofHex"].as_str().unwrap().to_string();
    let bands_sets: u64 = quoted["bandsSets"].as_str().unwrap().parse().unwrap();
    assert_eq!(bands_sets, 1);

    let position = key_of(&decode_hex_exact("positionHex", quoted["positionHex"].as_str().unwrap()).unwrap());
    let certificate = *blake3::hash(&hex::decode(&cert_hex).unwrap()).as_bytes();
    let address = |owner, position| panzk_zkvm::solana_squared::polytope_margin::settlement::Cover {
        owner, markets: mkts.clone(), posted, separable_collateral: separable, bands_sets: Some(bands_sets), cert_digest: certificate, position,
    }.escrow().address();
    let escrow = |owner| address(owner, position);
    let total = posted + FEE;
    let sign_cover = |n: &Net, amount: u64| {
        let tx = tx_of(&salt, &[], [alice.at(0), escrow(alice.at(0))].into_iter());
        let next = n.next();
        let d = leg_message(&n.member.inst, &next, tx, alice.at(0), &alice.pk(), Moves::lamports(-(amount as i64))).unwrap();
        alice.sign(&d)
    };

    // Adversarial checks: under-posted collateral and tampered `bands4.slbc` proof MUST be refused!
    let sig_bad = sign_cover(&n, total);
    assert!(!n
        .refused(MarketAct::Claims {
            of: Act::PolytopeCover {
                markets: mkts.clone(),
                coef: coef.clone(),
                prompt: false,
                posted: posted - 1,
                cert_hex: cert_hex.clone(),
                bands_proof_hex: Some(bands_proof_hex.clone()),
                bands_sets: Some(bands_sets),
                destinations: None,
                salt,
                payer: Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex: sig_bad.clone() },
                fee: FEE,
            },
        })
        .is_empty());

    let mut bad_proof_bytes = hex::decode(&bands_proof_hex).unwrap();
    bad_proof_bytes[0] ^= 0xFF;
    assert!(!n
        .refused(MarketAct::Claims {
            of: Act::PolytopeCover {
                markets: mkts.clone(),
                coef: coef.clone(),
                prompt: false,
                posted,
                cert_hex: cert_hex.clone(),
                bands_proof_hex: Some(hex::encode(&bad_proof_bytes)),
                bands_sets: Some(bands_sets),
                destinations: None,
                salt,
                payer: Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex: sig_bad.clone() },
                fee: FEE,
            },
        })
        .is_empty());

    let cover = |payer, destinations| MarketAct::Claims {
        of: Act::PolytopeCover {
            markets: mkts.clone(), coef: coef.clone(), prompt: false, posted, cert_hex: cert_hex.clone(),
            bands_proof_hex: Some(bands_proof_hex.clone()), bands_sets: Some(bands_sets), destinations, salt, payer, fee: FEE,
        },
    };
    let account = |signature_hex| cover(Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex }, None);
    let had = n.has(&alice.at(0), NATIVE)[0];
    let at = escrow(alice.at(0));
    let fee_only = account(sign_cover(&n, FEE));
    assert!(!n.refused(fee_only).is_empty());
    assert!(n.state.ledger.get(&at).is_none());
    assert!(n.m().polytope_covers.is_empty());
    assert_eq!(n.has(&alice.at(0), NATIVE)[0], had);
    let short = setup_user(&mut n, 0x73, total - 1, 0);
    let short_at = escrow(short.at(0));
    let tx = tx_of(&salt, &[], [short.at(0), short_at].into_iter());
    let d = leg_message(&n.member.inst, &n.next(), tx, short.at(0), &short.pk(), Moves::lamports(-(total as i64))).unwrap();
    let unfunded = cover(Payer::Account { signer_pubkey_hex: short.hex(), signature_hex: short.sign(&d) }, None);
    assert!(!n.refused(unfunded).is_empty());
    assert_eq!(n.has(&short.at(0), NATIVE)[0], i128::from(total - 1));
    assert!(n.state.ledger.get(&short_at).is_none() && n.m().polytope_covers.is_empty());
    let full = account(sign_cover(&n, total));
    let res = n.act(vec![full]);
    assert_eq!(n.has(&alice.at(0), NATIVE)[0], had - i128::from(total));
    assert_eq!(n.has(&at, NATIVE)[0], i128::from(posted));
    assert_eq!(res[0]["escrow"], hex::encode(address_of(&at)));
    // The account's proof authorizes only the original credit. Check its verifier
    // directly as well as the signed transaction, replay, and wire round trip above.
    {
        use panzk_zkvm::solana_squared::{Backend, Delta, LegStatement, evidence::{Form, Stripped, Verifier}};
        let deposit = n.m().polytope_covers[0].escrow();
        let v = Verifier::of(&n.member.world, Form::Step(&n.member.of), Stripped::Refuse);
        let accepts = |nonce, delta| {
            let statement = LegStatement {
                tx: [0; 50], key: wide(&at), nonce, slot: n.slot(), before: wide(&deposit.commitment()), after: wide(&deposit.commitment()),
                deltas: vec![Delta { asset: NATIVE, delta }],
            };
            v.leg(&wide(&deposit.vk()), &statement, &Proof::PolytopeCover(deposit))
        };
        assert!(accepts(0, posted as i64));
        assert!(!accepts(0, -(posted as i64)));
        assert!(!accepts(0, posted as i64 - 1));
        assert!(!accepts(1, posted as i64));
    }
    assert_eq!(res[0]["bands4Proven"], json!(true));
    assert_eq!(res[0]["savings"], json!(expected_savings.to_string()));
    let cview = endpoint_view(&n.member, &n.state.ledger, n.m(), n.slot());
    assert_eq!(cview["polytopeCovers"].as_array().unwrap().len(), 1);
    assert_eq!(cview["polytopeCovers"][0]["bands4Proven"], json!(true));
    assert_eq!(cview["polytopeCovers"][0]["proofMode"], "circuit_checked");
    let mut native = n.m().polytope_covers[0].clone();
    native.cover.bands_sets = None;
    assert_eq!(native.view(&n.member, &n.state.ledger)["proofMode"], "unproved");
    assert_eq!(native.view(&n.member, &n.state.ledger)["l1Proved"], false);
    let mview = view(&n.member, &n.state);
    assert_eq!(mview["polytopeCovers"], cview["polytopeCovers"]);
    // Even a fresh signature cannot post the same cover twice.
    let duplicate = account(sign_cover(&n, total));
    assert!(!n.refused(duplicate).is_empty());

    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord};
    let (pool, sk) = (n.member.pool.clone().unwrap(), [0x91; 32]);
    let wallet = Wallet::from_seed(&[0x92; 32], &pool5_pk_prf(&sk));
    n.batch(&[(pool.faucet, 1 << 44)], vec![]);
    n.batch(&[], vec![MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(wallet.address(&wallet.index(&[0; 8])).0) }]);
    let records = n.state.records.pool.iter().map(|r| NoteRecord {
        kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()), body: decode_hex_exact("", &r.body_hex).unwrap(), cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
    }).collect::<Vec<_>>();
    let owned = amm::receive(&wallet, &sk, &records)[0].1;
    let note = crate::claims::Receiver::Note { payment_address_hex: hex::encode(wallet.address(&wallet.index(&[1; 8])).0) };
    let destinations = crate::claims::Destinations { claimant: note.clone(), refund: note };
    let q = quote(&n.member, &n.state, &MarketQuote::PortfolioMargin {
        markets: mkts.clone(), coef: coef.clone(), prompt: false, salt, prove_bands: false, destinations: Some(destinations.clone()),
    }).unwrap();
    let at = address(pool.notes, key_of(&decode_hex_exact("positionHex", q["positionHex"].as_str().unwrap()).unwrap()));
    let tx = tx_of(&salt, &[], [pool.notes, at].into_iter());
    let from_note = |n: &Net, amount| {
        let spend = n.state.notes.as_ref().unwrap().pay_out(&owned, amount, &tx, [6; 24], n.member.profile(), [7; 32]).unwrap();
        cover(Payer::Note(Box::new(NotePays { spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(crate::book::a_record(&spend.made[0])), admission_hex: None })), Some(destinations.clone()))
    };
    let had = n.has(&pool.notes, NATIVE)[0];
    let fee_only = from_note(&n, FEE);
    assert!(!n.refused(fee_only).is_empty());
    assert!(n.state.ledger.get(&at).is_none());
    assert_eq!(n.m().polytope_covers.len(), 1);
    assert_eq!(n.has(&pool.notes, NATIVE)[0], had);
    // Reuse the same input note. A failed payment must not consume its nullifier.
    let full = from_note(&n, total);
    let mut anonymous = full.clone();
    if let MarketAct::Claims { of: Act::PolytopeCover { destinations, .. } } = &mut anonymous {
        *destinations = None;
    }
    assert!(n.refused(anonymous).contains("refund"));
    n.act(vec![full]);
    assert_eq!(n.has(&pool.notes, NATIVE)[0], had - i128::from(total));
    assert_eq!(n.has(&at, NATIVE)[0], i128::from(posted));
    assert_eq!(n.m().polytope_covers.len(), 2);
    assert!(n.m().polytope_covers.iter().all(|c| c.backed(&n.state.ledger)));
    // The price was above every sold band. Recover the whole deposit as
    // a spendable note at the address authorized by the original spend.
    let close = MarketAct::Claims { of: Act::PolytopeSettle { escrow_hex: hex::encode(address_of(&at)), receipts: vec![], legacy: None, only: None } };
    let res = n.act(vec![close.clone()]);
    assert_eq!(res[0]["excessCollateralRefund"], json!(posted.to_string()));
    assert_eq!(n.has(&at, NATIVE)[0], 0);
    assert_eq!(n.has(&pool.notes, NATIVE)[0], had - i128::from(FEE));
    let records = n.state.records.pool.iter().map(|r| NoteRecord {
        kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()), body: decode_hex_exact("", &r.body_hex).unwrap(), cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
    }).collect::<Vec<_>>();
    assert_eq!(amm::receive(&wallet, &sk, &records)[0].1.note.amount, posted);
    assert!(n.refused(close).contains("already settled"));

    // A v1 account deposit from a script and from a snapshot both require
    // the original opening. Only the signing owner can collect the funds.
    assert!(n.m().polytope_covers[0].position.is_none());
    let at = escrow(alice.at(0));
    let escrow_hex = hex::encode(address_of(&at));
    let opening = |prompt| Some(crate::claims::LegacyPosition { salt, coef: coef.clone(), prompt });
    let ask = |prompt| MarketQuote::PolytopeSettle { escrow_hex: escrow_hex.clone(), legacy: opening(prompt), only: None };
    assert!(quote(&n.member, &n.state, &ask(true)).is_err());
    let q = quote(&n.member, &n.state, &ask(false)).unwrap();
    let tx = key_of(&decode_hex_exact("tx", q["txHex"].as_str().unwrap()).unwrap());
    let d = leg_message(&n.member.inst, &n.next(), tx, alice.at(0), &alice.pk(), Moves::lamports(posted as i64)).unwrap();
    let receipt = crate::claims::Receipt { signer_pubkey_hex: alice.hex(), signature_hex: alice.sign(&d) };
    let had = n.has(&alice.at(0), NATIVE)[0];
    n.act(vec![MarketAct::Claims { of: Act::PolytopeSettle { escrow_hex, receipts: vec![receipt], legacy: opening(false), only: None } }]);
    assert_eq!(n.has(&alice.at(0), NATIVE)[0], had + i128::from(posted));
    assert_eq!(n.has(&at, NATIVE)[0], 0);
}

fn account_payer(u: &User) -> Payer {
    Payer::Account { signer_pubkey_hex: u.hex(), signature_hex: String::new() }
}

fn authorize(n: &Net, u: &User, mut of: Act) -> MarketAct {
    let q = quote(&n.member, &n.state, &MarketQuote::BearerTrade { of: Box::new(of.clone()) }).unwrap();
    let msg = hex::decode(q["message_hex"].as_str().unwrap()).unwrap();
    let payer = match &mut of {
        Act::DealerTrade { payer, .. } | Act::AutopoieticVenue { payer, .. } => payer,
        _ => unreachable!(),
    };
    let Payer::Account { signature_hex, .. } = payer else { unreachable!() };
    *signature_hex = u.sign(&msg);
    MarketAct::Claims { of }
}

fn balance(l: &Ledger, home: Root, kind: u64, owner: Root) -> i64 {
    panzk_zkvm::solana_squared::step::OwingPort { home, kind, owner }.balance(l).unwrap()
}

#[test]
fn normalized_spline_bearers_issue_from_zero_and_return_to_zero() {
    use panzk_zkvm::solana_squared::step::claims::stripped;
    let mut n = Net::new();
    let alice = setup_user(&mut n, 0x25, 30 * SOL, 0);
    let bob = setup_user(&mut n, 0x26, 30 * SOL, 0);
    n.sequencer.house = None;
    n.member.house = None;
    let (&market, h) = n.m().claims.iter().find(|(_, h)| h.of.name == "A forecast of the price").unwrap();
    let dealer = h.dealer.as_ref().unwrap();
    let home = dealer.address;
    let k = dealer.state.inventory.len();
    assert!(k >= 3 && dealer.nurbs.is_some());
    assert_eq!(dealer.state.inventory, vec![0; k]);
    let mut amounts = vec![0; k];
    amounts[..3].copy_from_slice(&[1_000_000, 420_000, 75_000]);
    let trade = |user, receive, deliver, id| Act::DealerTrade {
        market, receive, deliver, max_cost: None, min_payout: None, salt: [0xD3, id, 0, 0], payer: account_payer(user), fee: FEE,
    };
    let buy = authorize(&n, &alice, trade(&alice, vec![0; k], amounts.clone(), 1));
    let mut altered = buy.clone();
    if let MarketAct::Claims { of: Act::DealerTrade { deliver, .. } } = &mut altered {
        deliver[2] += 1;
    }
    n.refused(altered);
    let mut replay = n.state.ledger.clone();
    let a = n.batch(&[], vec![MempoolAction::Market { act: buy.clone() }]);
    a.tape.run().unwrap();
    replay.replay(&a.tape.published()).unwrap();
    assert_eq!(replay.root(), n.state.ledger.root());
    for (i, &amount) in amounts.iter().enumerate() {
        assert_eq!(balance(&replay, home, i as u64, alice.at(0)), amount as i64);
        assert_eq!(balance(&replay, home, i as u64, home), -(amount as i64));
    }
    let d = n.m().claims[&market].dealer.as_ref().unwrap();
    assert_eq!(d.state.inventory.iter().min(), Some(&0));
    assert_eq!(n.has(&home, 0)[0] - d.state.cash, 1_000_000);
    let i = a.proofs.iter().position(|p| matches!(p, Proof::OwingPort(_))).unwrap();
    let mut wrong = a.proofs.clone();
    if let Proof::OwingPort(c) = &mut wrong[i] { c.home = bob.at(0); }
    assert!(stripped(&n.member.world, &n.member.of, a.batch.claims(), &wrong).is_err());
    let mut missing = a.batch.claims().to_vec();
    missing.remove(i);
    let mut proofs = a.proofs.clone();
    proofs.remove(i);
    assert!(stripped(&n.member.world, &n.member.of, &missing, &proofs).is_err());
    n.refused(buy);
    n.refused(authorize(&n, &bob, trade(&bob, amounts.clone(), vec![0; k], 2)));
    let sell = authorize(&n, &alice, trade(&alice, amounts, vec![0; k], 3));
    let a = n.batch(&[], vec![MempoolAction::Market { act: sell }]);
    a.tape.run().unwrap();
    for i in 0..k as u64 {
        assert_eq!(balance(&n.state.ledger, home, i, alice.at(0)), 0);
        assert_eq!(balance(&n.state.ledger, home, i, home), 0);
    }
    let d = n.m().claims[&market].dealer.as_ref().unwrap();
    assert_eq!(d.state.inventory, vec![0; k]);
    assert_eq!(n.has(&home, 0)[0], d.state.cash);
}

#[test]
fn autopoietic_lp_lock_trade_fee_split_and_burn() {
    use panzk_zkvm::solana_squared::autopoietic_venue::*;
    use panzk_zkvm::solana_squared::bounty::KernelTerms;
    let mut n = Net::new();
    let lp = setup_user(&mut n, 0x28, 10 * SOL, 100_000);
    let trader = setup_user(&mut n, 0x29, 10 * SOL, 0);
    let words = |ns: &[u32]| ns.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
    let slbc = [b"SLBC".to_vec(), words(&[1, 1, 1, 0, 0, 0, 0, 0])].concat();
    let slrn = [b"SLRN".to_vec(), words(&[1, 1, 0, 0, 0])].concat();
    let key = VenueKey {
        base: n.e().asset, quote: NATIVE, reward: n.e().asset, lot_size: 100, prices: vec![100_000, 120_000, 140_000],
        kappa_bps: 120, kappa_prime_bps: 80, dealer: None, compile_bps: 1_500, keeper_bps: 500,
        reserve_floor: 0, epoch_cap: 0, epoch_slots: 1, liquidity: DepthCurve { target: 1, per_slot: 0 },
        feeds: vec![], keeper: Curve { grace: 1000, per_slot: 0, cap: 0 },
        kernel: KernelTerms { owner: [0; 32], sponsor: [0; 32], reward: 0, given: 1, weights: Default::default(),
            max_steps: 8, max_nodes: 64, number: 0 },
        first_kernel: kernel_digest(&slbc, &slrn), min_shares: 10, start_slot: n.slot(), number: 0,
    };
    let home = short(&key.home());
    let epoch = n.slot();
    let venue = key.genesis(slbc, slrn).unwrap();
    let run = |n: &mut Net, u: &User, before, action| {
        let proof = AutopoieticLeg { key: key.clone(), before, action };
        let act = authorize(n, u, Act::AutopoieticVenue {
            leg_hex: hex::encode(proof.to_bytes()), payer: account_payer(u), salt: [0xAA, n.slot(), 1, 2], fee: FEE,
        });
        let a = n.batch(&[], vec![MempoolAction::Market { act }]);
        a.tape.run().unwrap();
        let v = a.results[0].as_ref().unwrap();
        AutopoieticLeg::from_bytes(&hex::decode(v["next_leg_hex"].as_str().unwrap()).unwrap()).unwrap().before
    };
    let locked = run(&mut n, &lp, venue, AutopoieticMove::LockShieldedLp { shares: 10, open_at: Some(1) });
    assert_eq!(balance(&n.state.ledger, home, lp_kind(epoch), home), -10);
    assert_eq!(balance(&n.state.ledger, home, lp_kind(epoch), lp.at(0)), 10);
    let traded = run(&mut n, &trader, locked, AutopoieticMove::TradeWithFeeSplit { route: Route::Ladder { delta_lots: 2 } });
    assert!(traded.vault.fee_pot > 0 && traded.gauge.keeper_pot > 0 && traded.gauge.kernel.bounty > 0);
    assert_eq!(n.has(&trader.at(0), key.base)[1], 200);
    let closed = run(&mut n, &lp, traded, AutopoieticMove::BurnShieldedLp { epoch, shares: 10 });
    assert_eq!(closed.vault.depth(), 0);
    assert_eq!(balance(&n.state.ledger, home, lp_kind(epoch), home), 0);
    assert_eq!(balance(&n.state.ledger, home, lp_kind(epoch), lp.at(0)), 0);
    assert_eq!(n.has(&home, key.base)[1], 0);
}

#[test]
fn a_dealer_right_moves_into_pool5_and_back_once() {
    use crate::claims::Bearer;
    use panzk_zkvm::solana_squared::shielded_amm::{Owned, Shielded, ShieldedKey, owner_of, shield_salt};
    use panzk_zkvm::solana_squared::step::StepRightsBook;
    let mut n = Net::new();
    let user = setup_user(&mut n, 0x32, 8 * SOL, 0);
    let (&market, d) = n.m().claims.iter().find_map(|(at, h)| Some((at, h.dealer.as_ref()?))).unwrap();
    let (home, k) = (d.address, d.state.inventory.len());
    let mut deliver = vec![0; k];
    deliver[0] = 300_000;
    let buy = authorize(&n, &user, Act::DealerTrade { market, receive: vec![0; k], deliver, max_cost: None, min_payout: None,
        payer: account_payer(&user), salt: [0xD3, 4, 1, 0], fee: FEE });
    n.act(vec![buy]);
    let asset = panzk_zkvm::solana_squared::scoring_dealer::dealer_leg_sub_asset(&wide(&home), 0);
    let key = ShieldedKey { asset, pool: wide(&home), slack: [0; 2], floor: 1, epoch_slots: 128, out: None };
    let first = Shielded::new(key, n.member.inst, [0; 4], 0).commitment();
    let pool = home_of(&short(&key.digest()), None, &first, 0);
    let sh = Shielded::new(key, n.member.inst, pool, 0);
    let qty = 200_000;
    let note = DrgPool5Note::standard(note_asset(asset), qty, owner_of(&[9; 32], &[8; 32]), [7; 24]);
    let owned = Owned { note, key: [9; 32], guard: [8; 32] };
    let route = |n: &Net, deposit: bool, salt: Root| {
        let at = user.at(0);
        let (from, to) = if deposit { (at, pool) } else { (pool, at) };
        let rights = StepRightsBook::transfer(home, 0, from, to, qty).unwrap();
        let keys: Vec<_> = [from, to].into_iter().chain(rights.keys()).collect();
        let tx = tx_of(&salt, &[], keys.iter().copied());
        let v = n.state.ledger.get(&at).unwrap().as_vk().unwrap();
        let claim = Claim::Leg { tx, key: at, before: short(&v.commitment), commitment: short(&v.commitment),
            moves: Moves::lamports(-(FEE as i64)), slot: n.slot(), nonce: v.nonce, vk: short(&v.vk) };
        let signature_hex = user.sign(&rights.message(&n.member.inst, &claim).unwrap());
        (tx, Opening { exits: vec![], keys }, Bearer::Account { signer_pubkey_hex: user.hex(), signature_hex })
    };
    let pool_leg = |made: &panzk_zkvm::solana_squared::shielded_amm::Made| Bearer::Pool {
        address: pool, commitment: made.after.commitment(),
        proof_hex: hex::encode(crate::wire::encode_claim_proof(&Proof::Shielded(Box::new(made.leg.clone()))).unwrap()),
    };
    let salt = shield_salt(&[note], 0);
    let (_, opening, from) = route(&n, true, salt);
    let made = sh.shield(vec![note], 0, opening, n.slot()).unwrap();
    n.act(vec![MarketAct::Claims { of: Act::BearerTransfer { home, kind: 0, from, to: pool_leg(&made), amount: qty, salt, fee: FEE } }]);
    assert_eq!(balance(&n.state.ledger, home, 0, pool), 200_000);
    assert_eq!(balance(&n.state.ledger, home, 0, user.at(0)), 100_000);
    assert_eq!(balance(&n.state.ledger, home, 0, home), -300_000);
    let salt = [71, 11, 9, 12];
    let (tx, opening, to) = route(&n, false, salt);
    let spend = made.after.pay_right(&owned, qty, &tx, [2; 24], n.member.of.profile, [5; 32]).unwrap();
    let paid = made.after.paid_right(spend, qty, salt, opening, n.slot()).unwrap();
    let withdraw = MarketAct::Claims { of: Act::BearerTransfer { home, kind: 0, from: pool_leg(&paid), to, amount: qty, salt, fee: FEE } };
    n.act(vec![withdraw.clone()]);
    assert_eq!(balance(&n.state.ledger, home, 0, pool), 0);
    assert_eq!(balance(&n.state.ledger, home, 0, user.at(0)), 300_000);
    n.refused(withdraw);
}

#[test]
fn bearer_bin_and_whole_cover_round_trip_under_both_ledger_forms() {
    use panzk_zkvm::solana_squared::{Action, Delta, Exec, Leg, Rules, State as Kernel, VkAccount, evidence, step};
    use panzk_zkvm::solana_squared::dark_ladder::{EntrySide, bin_sub_asset_kind};
    use panzk_zkvm::solana_squared::scoring_dealer::derive_drg_right_sub_asset;
    use panzk_zkvm::solana_squared::step::claims::stripped;
    use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, Reserved, RENT};
    use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;

    let n = Net::new();
    let chain = evidence::Chain {
        id: [1; 50], assets: Default::default(), bridged: Default::default(), profile: n.member.of.profile,
        programs: Programs { deployed: vec![], token: SPL_TOKEN_PROGRAM_ID, reserved: Reserved::runtime(), rent: RENT },
    };
    let user = User(SigningKey::from_bytes(&[0x37; 32]));
    let desc = VkDesc::Signer(user.pk());
    let owner = user.at(0);
    let user_vk = |vk, cash| VkAccount { vk, commitment: wide(&PLAIN), nonce: 0, floor: None, port: vec![(NATIVE, cash), (7, 50)] };
    let both = |vk, first, kind, steps: [(Proof, [u8; 50], i64, i64); 2]| {
        let at = home_of(&short(&vk), None, &short(&first), 0);
        let home = evidence::home(&vk, None, &first, 0);
        let mut world = evidence::World::default();
        let asset = world.register_sub_asset(&chain, home, kind).unwrap();
        assert_eq!(asset, derive_drg_right_sub_asset(&home, kind));
        let verifier = evidence::Verifier::new(&world, &chain);
        let rules = Rules {
            bridged: &|a| chain.is_bridged(a), asset_of: &|k| chain.asset_of(k), first: 0, deposits: &[],
            empty: chain.empty_account(), place: None, names: &|_| Some(vec![wide(&owner), home]),
            handover_tx: &|_, _, _| unreachable!(), home: &evidence::home,
        };
        let mut state = Kernel::default().apply(&rules, &verifier, &Action::Register(vk)).unwrap();
        state = state.apply(&rules, &verifier, &Action::Create { vk, floor: None, commitment: first, number: 0, admission: None }).unwrap();
        state.accounts.put(wide(&owner), Account::Vk(user_vk(desc.digest(), 1000))).unwrap();
        let genesis = Ledger::genesis(vec![(owner, Account::Vk(user_vk(wide(&vk_of(&desc)), 0)))], &[short(&vk)]).unwrap();
        let mut b = step::Batch::new(n.member.inst, &genesis);
        b.deposit(owner, 1000).unwrap();
        assert_eq!(b.create(short(&vk), None, short(&first), 0).unwrap(), at);
        let mut proofs = vec![];
        for (i, (proof, after, cash, tokens)) in steps.into_iter().enumerate() {
            let units = if i == 0 { 1 } else { -1 };
            let mut rights = step::StepRightsBook::default();
            rights.issue(at, kind, owner, units).unwrap();
            let leg = |key, commitment, sign: i64| StepLeg { key, commitment, auth: Auth::Claimed, moves: Moves {
                lamports: sign * cash, asset: if tokens == 0 { NATIVE } else { 7 }, amount: sign * tokens,
            }};
            let salt = [30, i as u64, 1, 2];
            let tx = Transaction { salt, legs: vec![leg(owner, PLAIN, -1), leg(at, short(&after), 1)], ..Default::default() };
            let cells = b.transaction_with_rights(&tx, &rights).unwrap();
            let msg = rights.message(&n.member.inst, &b.claims()[proofs.len()]).unwrap();
            proofs.push(Proof::Signed { desc: desc.clone(), signature: user.0.sign(&msg).to_bytes() });
            proofs.push(proof.clone());
            proofs.extend(cells);
            assert_eq!(balance(b.ledger(), at, kind, owner), 1 - i as i64);
            assert_eq!(balance(b.ledger(), at, kind, at), i as i64 - 1);

            let deltas = |sign: i64| [(NATIVE, cash), (7, tokens), (asset, -units)].into_iter()
                .filter(|(_, d)| *d != 0).map(|(asset, n)| Delta { asset, delta: n * sign }).collect();
            let tx = wide(&salt);
            let mut pay = Leg { key: wide(&owner), commitment: wide(&PLAIN), deltas: deltas(-1), proof: proof.clone(), skip: 0 };
            let account = state.accounts.get(&pay.key).unwrap().unwrap().as_vk().unwrap();
            let signature = user.0.sign(&account.states(tx, state.slot, &pay).digest()).to_bytes();
            pay.proof = Proof::Signed { desc: desc.clone(), signature };
            let issue = Leg { key: home, commitment: after, deltas: deltas(1), proof, skip: 0 };
            state = state.apply(&rules, &verifier, &Action::Exec(Exec { tx, writes: vec![], evidence: None,
                legs: vec![pay, issue], exits: vec![], fee: 0 })).unwrap();
            for (k, expected) in [(wide(&owner), 1 - i as i128), (home, i as i128 - 1)] {
                assert_eq!(net(&state.accounts.get(&k).unwrap().unwrap().holds(), asset), expected);
            }
        }
        b.proving_tape().run().unwrap();
        stripped(&n.member.world, &n.member.of, b.claims(), &proofs).unwrap();
    };

    let cover = evidence::PolytopeEscrow { cover: [87; 4], posted: 125 };
    let fund = Proof::PolytopeCover(cover);
    both(cover.bearer_vk(), wide(&cover.commitment()), step::bearer_venues::COVER_KIND, [
        (fund.clone(), wide(&cover.bearer_state(1).unwrap()), 125, 0),
        (fund, wide(&cover.bearer_state(2).unwrap()), -125, 0),
    ]);
    let key = DarkLadderKey { asset: 7, lot_size: 5, number: 9 };
    let kind = bin_sub_asset_kind(1, EntrySide::Base);
    let label = DarkLadderLeg::bin_label(kind);
    let empty = DarkLadderVault::new(vec![], 0).unwrap();
    let post = DarkLadderLeg { before: empty.clone(), key, signature: None,
        action: DarkLadderMove::PostBin { owner: label, price: 50, lots: 3 } };
    let funded = post.step().unwrap().0;
    let tap = DarkLadderLeg { before: funded.clone(), key, signature: None,
        action: DarkLadderMove::TapOut { owner: label, price: None } };
    let closed = tap.step().unwrap().0;
    both(key.bearer_vk(), vault_commitment(&empty), kind, [
        (Proof::DarkLadder(Box::new(post)), vault_commitment(&funded), 0, 15),
        (Proof::DarkLadder(Box::new(tap)), vault_commitment(&closed), 0, -15),
    ]);
}

#[test]
fn cell_registration_and_insufficient_funds_roll_back_atomically() {
    use panzk_zkvm::solana_squared::step::{Batch, OwingPort, StepRightsBook, account};
    let (home, holder) = ([13; 4], [19; 4]);
    let vk = [21; 4];
    let leg = |key| StepLeg { key, commitment: PLAIN, moves: Moves::default(), auth: Auth::Claimed };
    let t = Transaction { legs: vec![leg(holder), leg(home)], ..Default::default() };
    let cell = OwingPort { home, kind: 3, owner: holder };
    let genesis = |reg: &[Root]| Ledger::genesis(vec![(home, account(&vk, &PLAIN)), (holder, account(&vk, &PLAIN))], reg).unwrap();
    let mut rights = StepRightsBook::default();
    rights.issue(home, 3, holder, 11).unwrap();
    let refuse = |l: Ledger, t: &Transaction, r: &StepRightsBook| {
        let mut b = Batch::new([4; 4], &l);
        let before = b.proving_tape();
        assert!(b.transaction_with_rights(t, r).is_err());
        assert_eq!(before, b.proving_tape());
    };
    // The low 32 bits alone cannot reserve an account or a bearer asset.
    let mut prefix = cell.vk();
    prefix[0] ^= 1 << 32;
    let mut independent = Batch::new([4; 4], &genesis(&[prefix]));
    independent.transaction_with_rights(&t, &rights).unwrap();
    assert!(independent.ledger().is_registered(&prefix));
    assert!(independent.ledger().is_registered(&cell.vk()));
    assert_eq!(cell.balance(independent.ledger()).unwrap(), 11);
    // Two issuers naming the same full asset still conflict.
    let mut occupied = cell.vk();
    occupied[2] ^= 1;
    refuse(genesis(&[occupied]), &t, &rights);
    // Registration changes the derived issuer index in the draft only.
    let snapshot = independent.ledger().to_snapshot_bytes();
    let failed = independent.try_append(|draft| {
        draft.register(occupied)?;
        assert!(cell.balance(draft.ledger()).is_err());
        Err(panzk_zkvm::solana_squared::step::StepError::Refused)
    });
    assert!(failed.is_err());
    assert_eq!(cell.balance(independent.ledger()).unwrap(), 11);
    let restored = Ledger::from_snapshot_bytes(&snapshot).unwrap();
    assert_eq!(cell.balance(&restored).unwrap(), 11);
    for i in 1..4 {
        let mut other = cell.vk();
        other[i] ^= 1;
        let mut register = Batch::new([4; 4], &restored);
        register.register(other).unwrap();
        let data = register.proving_tape().published();
        let mut replayed = restored.clone();
        replayed.replay(&data).unwrap();
        let conflict = Err(panzk_zkvm::solana_squared::step::StepError::Place);
        assert_eq!(cell.balance(&replayed), conflict);
        assert_eq!(cell.balance(&restored).unwrap(), 11);
        // Also apply the same tape to a private, warm index.
        let mut fresh = Ledger::from_snapshot_bytes(&snapshot).unwrap();
        assert_eq!(cell.balance(&fresh).unwrap(), 11);
        fresh.replay(&data).unwrap();
        assert_eq!(cell.balance(&fresh), conflict);
        assert_eq!(fresh.to_snapshot_bytes(), replayed.to_snapshot_bytes());
        assert_eq!(cell.balance(&Ledger::from_snapshot_bytes(&fresh.to_snapshot_bytes()).unwrap()), conflict);
    }
    let mut more = rights.clone();
    more.0[0].1 += 1;
    refuse(genesis(&[]), &t, &more);
    let mut duplicate = rights.clone();
    duplicate.0.extend_from_slice(&rights.0);
    refuse(genesis(&[]), &t, &duplicate);
    let mut foreign = rights.clone();
    for (opening, _) in &mut foreign.0 { opening.home = [9; 4]; }
    refuse(genesis(&[]), &t, &foreign);
    let mut overdraft = t.clone();
    overdraft.legs[1].moves = Moves { lamports: 0, asset: 7, amount: -1 };
    refuse(genesis(&[]), &overdraft, &rights);
    overdraft.legs[1].moves = Moves::lamports(-1);
    refuse(genesis(&[]), &overdraft, &rights);
}

#[test]
fn settlement_modes_follow_claims_not_the_network_label() {
    let mut n = Net::new();
    let markets = view(&n.member, &n.state);
    assert_eq!(markets["l1Proved"], false);
    assert_eq!(markets["rootBook"]["proofMode"], "unproved");
    assert_eq!(markets["rootBook"]["l1Proved"], false);
    assert!(markets["rootBook"].get("queueProofMode").is_none());
    assert_eq!(markets["hall"]["proofMode"], "unproved");
    assert_eq!(markets["clmm"]["proofMode"], "circuit_checked");
    assert_eq!(markets["clmm"]["l1Proved"], false);
    assert_eq!(markets["books"][0]["proofMode"], "circuit_checked");
    assert_eq!(markets["flowCurve"]["proofMode"], "circuit_checked");
    assert_eq!(markets["darkLadder"]["proofMode"], "circuit_checked");
    let index = markets["venueProofs"].as_array().unwrap();
    let dealers = |markets: &serde_json::Value| {
        let rows = markets["venueProofs"].as_array().unwrap();
        let mut count = 0;
        for dealer in markets["claims"].as_array().unwrap().iter().filter_map(|v| v["dealer"].as_object()) {
            assert_eq!(dealer["proofMode"], "circuit_checked");
            assert!(rows.iter().any(|row| row["venue"] == "scoringDealer" && row["address"] == dealer["address"] && row["proofMode"] == dealer["proofMode"]));
            count += 1;
        }
        assert_eq!(count, 2);
    };
    for d in n.m().claims.values().filter_map(|h| h.dealer.as_ref()) {
        let vk = n.state.ledger.get(&d.address).unwrap().as_vk().unwrap().vk;
        assert_eq!(vk, wide(&vk_of(&VkDesc::ScoringDealer(d.key))));
        assert!(panzk_zkvm::solana_squared::venue_circuit::dealer_supported(&d.state));
        assert!(!panzk_zkvm::solana_squared::venue_circuit::mosaic_dealer_supported(&d.state));
    }
    dealers(&markets);
    assert!(index.iter().all(|row| row["proofMode"] != "l1_proof" && row["l1Proved"] == false));
    // A dealer whose payoff matrix is outside `dealer_supported` falls back to `unproved`.
    let mut unsupported = n.m().claims.values().find_map(|h| h.dealer.as_ref()).unwrap().clone();
    unsupported.state.states[0][0] -= 1;
    assert_eq!(ProofMode::dealer(&n.member, &n.state.ledger, &unsupported), ProofMode::Unproved);
    // Only a proof vault that actually shows its note legs can use the L1 label.
    n.member.claimless = true;
    n.member.proved = true;
    n.member.pool.as_mut().unwrap().shielded.out.as_mut().unwrap().legs = false;
    assert_eq!(ProofMode::pool(&n.member), ProofMode::CircuitChecked);
    n.member.pool.as_mut().unwrap().shielded.out.as_mut().unwrap().legs = true;
    let mixed = view(&n.member, &n.state);
    assert_eq!(mixed["l1Proved"], true);
    assert_eq!(mixed["flowCurve"]["proofMode"], "l1_proof");
    assert_eq!(mixed["flowCurve"]["l1Proved"], true);
    assert_eq!(mixed["hall"]["proofMode"], "unproved");
    assert!(mixed["rootBook"].get("queuedOrders").is_none());
    assert_eq!(mixed["books"][0]["proofMode"], "circuit_checked");
    assert!(mixed["venueProofs"].as_array().unwrap().iter().all(|row| row["l1Proved"] == true));
    // Enabling the `venues` room does NOT falsely stamp legacy VkDesc::* accounts as l1_proof:
    // only accounts whose actual on-ledger VK is a canonical Mosaic step key receive l1_proof.
    n.member.venues = true;
    let with_room = view(&n.member, &n.state);
    dealers(&with_room);
    assert_eq!(with_room["darkLadder"]["proofMode"], "circuit_checked");

    // Real `venues`-room proof network (`KeygenOptions::new` -> `L1ExecutionKind::in_room("venues")`):
    // accounts with proved L1 keys (`clmm`, house book, `rootBook`, `flowCurve`) report `l1_proof`,
    // legacy circuit-checked venues (`darkLadder`) remain `circuit_checked`, and unproved venues
    // (`hall`, claims markets) remain `unproved`.
    let proved_dir = tempfile::tempdir().unwrap();
    let made = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
        max_seqs: 1,
        max_rounds: 1,
        ticket_bits: 0,
        ..crate::cli::KeygenOptions::new(proved_dir.path().join("venues"))
    })
    .unwrap();
    let mut proved_env = crate::book::Env::new(&made.manifest, None, &proved_dir.path().join("env")).unwrap();
    assert!(proved_env.proved && proved_env.venues && proved_env.claimless);
    let proved_state = DeskState::genesis(&proved_env, &made.manifest).unwrap();
    let proved_markets = view(&proved_env, &proved_state);
    assert_eq!(proved_markets["l1Proved"], true);
    assert_eq!(proved_markets["clmm"]["proofMode"], "l1_proof");
    assert_eq!(proved_markets["books"][0]["proofMode"], "l1_proof");
    assert_eq!(proved_markets["rootBook"]["proofMode"], "l1_proof");
    assert_eq!(proved_markets["flowCurve"]["proofMode"], "l1_proof");
    assert_eq!(proved_markets["hall"]["proofMode"], "unproved");
    assert_eq!(proved_markets["darkLadder"]["proofMode"], "circuit_checked");

    let mosaic_venues = [
        ("scoringDealer", panzk_zkvm::solana_squared::step::closed::mosaic::Venue::ScoringDealer),
        ("darkLadder", panzk_zkvm::solana_squared::step::closed::mosaic::Venue::DarkLadder),
        ("polytopeMargin", panzk_zkvm::solana_squared::step::closed::mosaic::Venue::PolytopeMargin),
        ("kernelBounty", panzk_zkvm::solana_squared::step::closed::mosaic::Venue::KernelBounty),
    ];
    let mut mosaic_accounts = Vec::new();
    for (i, &(name, venue)) in mosaic_venues.iter().enumerate() {
        let vk = venue.registration().step_key();
        let addr = home_of(&vk, None, &[i as u64 + 1; 4], 0);
        let acc = panzk_zkvm::solana_squared::Account::Vk(panzk_zkvm::solana_squared::VkAccount {
            vk: wide(&vk), floor: None, commitment: wide(&[i as u64 + 1; 4]), nonce: 0, port: vec![(NATIVE, 0)],
        });
        mosaic_accounts.push((name, addr, acc));
    }
    let mut mosaic_state = proved_state.clone();
    mosaic_state.ledger = panzk_zkvm::solana_squared::step::Ledger::genesis(
        mosaic_accounts.iter().map(|(_, addr, acc)| (*addr, acc.clone())).collect(),
        &[],
    )
    .unwrap();
    let mosaic_rows = crate::core::venue_modes::venue_proofs(&proved_env, &mosaic_state);
    for (name, addr, _) in &mosaic_accounts {
        let hex_addr = hex::encode(address_of(addr));
        assert!(
            mosaic_rows.iter().any(|row| row["venue"] == *name && row["address"] == hex_addr && row["proofMode"] == "l1_proof" && row["l1Proved"] == true),
            "expected {name} at {hex_addr} to report l1_proof in venues room: {mosaic_rows:?}"
        );
    }
    // On an unproved vault, even Mosaic-keyed accounts never claim l1_proof.
    proved_env.proved = false;
    let unproved_rows = crate::core::venue_modes::venue_proofs(&proved_env, &mosaic_state);
    assert!(unproved_rows.iter().all(|row| row["proofMode"] != "l1_proof" && row["l1Proved"] == false));
}

#[test]
fn settlement_modes_three_leg_dealer_trades_in_a_verified_batch() {
    let mut n = Net::new();
    let trader = setup_user(&mut n, 0x32, 10 * SOL, 0);
    // A market of three ranges that somebody opens, and a dealer that its trader seeds.
    let mut of = n.m().claims.values().find(|h| h.of.name == "Where the price ends").unwrap().of.clone();
    let Shape::Ranges { cuts } = &mut of.shape else { unreachable!() };
    cuts.truncate(2);
    of.legs = ["Low", "Middle", "High"].map(String::from).to_vec();
    of.dealer = None;
    let opened = n.act(vec![MarketAct::Claims { of: Act::Open { of } }]);
    let market = key_of(&decode_hex_exact("market", opened[0]["address_hex"].as_str().unwrap()).unwrap());
    let key = n.m().claims[&market].market.key.clone();
    let config = DealerConfig::for_basis(&key.basis, 100_000_000).unwrap();
    let (states, _, _) = key_dealer_states(&key).unwrap();
    let empty = ScoringDealerState {
        b: config.b, cash: 0, inventory: vec![0; 3], states, kappa_bps: config.kappa_bps, kappa_prime_bps: config.kappa_prime_bps,
    };
    let home = home_of(&vk_of(&VkDesc::ScoringDealer(DealerKey::of(market, &empty, 0))), None, &short(&dealer_commitment(&empty)), 0);
    let salt = [0x53, 0, 0, 0];
    let tx = tx_of(&salt, &[], [trader.at(0), home].into_iter());
    let pays = Moves::lamports(-((config.subsidy + FEE) as i64));
    let signature_hex = trader.sign(&leg_message(&n.member.inst, &n.next(), tx, trader.at(0), &trader.pk(), pays).unwrap());
    let payer = Payer::Account { signer_pubkey_hex: trader.hex(), signature_hex };
    let seeded = n.act(vec![MarketAct::Claims { of: Act::SeedDealer { market, config, salt, payer, fee: FEE } }]);
    assert_eq!(seeded[0]["proofMode"], "circuit_checked");
    assert_eq!(n.m().claims[&market].dealer.as_ref().unwrap().address, home);
    let mut amounts = vec![1_000_000, 0, 0];
    let mut zero = vec![0; 3];
    for i in 1..=2 {
        let trade = authorize(&n, &trader, Act::DealerTrade {
            market, receive: zero.clone(), deliver: amounts.clone(), max_cost: None, min_payout: None,
            salt: [0x53, i, 0, 0], payer: account_payer(&trader), fee: FEE,
        });
        let out = n.act(vec![trade]);
        assert_eq!(out[0]["view"]["proofMode"], "circuit_checked");
        assert_eq!(balance(&n.state.ledger, home, 0, trader.at(0)), if i == 1 { 1_000_000 } else { 0 });
        std::mem::swap(&mut amounts, &mut zero);
    }
    let views = view(&n.member, &n.state);
    let at = hex::encode(address_of(&home));
    assert!(views["venueProofs"].as_array().unwrap().iter().any(|v| v["address"] == at && v["proofMode"] == "circuit_checked"));
}
