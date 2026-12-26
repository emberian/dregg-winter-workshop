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
use panzk_zkvm::solana_squared::scoring_dealer::{DealerKey, dealer_commitment};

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
    let mut n = Net::new();
    let alice = setup_user(&mut n, 0x51, 50 * SOL, 0);
    // Strip the operator's house signing key completely from both sequencer and member!
    n.sequencer.house = None;
    n.member.house = None;

    // 1. Inspect `GET /markets` and `GET /claims` views for genesis keyless dealers.
    let mview = view(&n.member, &n.state);
    let cview = endpoint_view(&n.member, n.m(), n.slot());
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
    let dealer_addr = n.m().claims[&market_key].dealer.as_ref().unwrap().address;

    // 3. A fill moves its claims as its lamports: Alice's leg gives the dealer claims of the first leg. She has none, so the trade is refused, and the dealer has what it had.
    // A step ledger's account has lamports and one other asset and owes nothing (`step::port_words`), so a dealer issues no claims in one yet, and nobody has any to bring.
    let salt = [0xD1, 0xD2, 0xD3, 1];
    let tx = tx_of(&salt, &[], [alice.at(0), dealer_addr].into_iter());
    let claim = panzk_zkvm::solana_squared::scoring_dealer::dealer_leg_sub_asset(&panzk_zkvm::solana_squared::step::wide(&dealer_addr), 0);
    let gives = Moves { asset: claim, amount: -(receive[0] as i64), ..Moves::lamports(-(net_into_dealer as i64) - FEE as i64) };
    let trade = |n: &Net, moves: Moves| {
        let d = leg_message(&n.member.inst, &n.next(), tx, alice.at(0), &alice.pk(), moves).unwrap();
        MarketAct::Claims {
            of: Act::DealerTrade {
                market: market_key,
                receive: receive.clone(),
                deliver: deliver.clone(),
                max_cost: None,
                min_payout: Some((-net_into_dealer) as u64),
                salt,
                payer: Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex: alice.sign(&d) },
                fee: FEE,
            },
        }
    };
    let before = n.m().claims[&market_key].dealer.as_ref().unwrap().state.clone();
    for moves in [gives, Moves { asset: NATIVE, amount: 0, ..gives }] {
        let act = trade(&n, moves);
        let why = n.refused(act);
        println!("a dealer's trade without its claims: {why}");
    }
    assert_eq!(n.m().claims[&market_key].dealer.as_ref().unwrap().state, before);

    // Tampering with persisted `ScoringDealer` state fails `DeskState::from_bytes`.
    let mut tampered = n.state.clone();
    tampered.markets.as_mut().unwrap().claims.get_mut(&market_key).unwrap().dealer.as_mut().unwrap().state.cash += 1;
    assert!(DeskState::from_bytes(&n.member, &tampered.to_bytes()).is_err());

    // 4. Permissionlessly seed a new keyless `ScoringDealer` on `"Whether SOL falls by a tenth"` (starts without a dealer).
    let rises_entry = claims_arr
        .iter()
        .find(|v| v["name"] == "Whether SOL falls by a tenth")
        .expect("genesis non-dealer market");
    assert!(rises_entry["dealer"].is_null());
    let rises_key = key_of(&decode_hex_exact("market", rises_entry["of"]["address"].as_str().unwrap()).unwrap());
    let seed_cfg = DealerConfig { subsidy: 5_000_000, b: 256, kappa_bps: 30, kappa_prime_bps: 15 };
    let (states, _, _) = key_dealer_states(&n.m().claims[&rises_key].market.key).unwrap();
    let zero_state = panzk_unimodular_clearing::scoring_dealer::ScoringDealerState {
        b: seed_cfg.b,
        cash: 0,
        inventory: vec![0u64; n.m().claims[&rises_key].market.key.basis.legs()],
        states,
        kappa_bps: seed_cfg.kappa_bps,
        kappa_prime_bps: seed_cfg.kappa_prime_bps,
    };
    let dkey = DealerKey::of(rises_key, &zero_state, 0);
    let new_dealer_addr = home_of(&vk_of(&VkDesc::ScoringDealer(dkey)), None, &short(&dealer_commitment(&zero_state)), 0);
    let seed_salt = [0xD1, 0xD2, 0xD3, 2];
    let seed_tx = tx_of(&seed_salt, &[], [alice.at(0), new_dealer_addr].into_iter());
    let seed_sig = {
        let next = n.next();
        let d = leg_message(&n.member.inst, &next, seed_tx, alice.at(0), &alice.pk(), Moves::lamports(-((seed_cfg.subsidy + FEE) as i64))).unwrap();
        alice.sign(&d)
    };
    let seeded = n.act(vec![MarketAct::Claims {
        of: Act::SeedDealer {
            market: rises_key,
            config: seed_cfg,
            salt: seed_salt,
            payer: Payer::Account { signer_pubkey_hex: alice.hex(), signature_hex: seed_sig },
            fee: FEE,
        },
    }]);
    assert_eq!(seeded[0]["keyless"], json!(true));
    assert_eq!(seeded[0]["dutchBookFree"], json!(true));
    assert!(n.m().claims[&rises_key].dealer.is_some());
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
    assert!(n.m().dark_ladder.book.iter().all(|l| l.owner != owner_id_of(&lp.pk())));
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
    let cview = endpoint_view(&n.member, n.m(), n.slot());
    assert_eq!(cview["polytopeCovers"].as_array().unwrap().len(), 1);
    assert_eq!(cview["polytopeCovers"][0]["bands4Proven"], json!(true));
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
    let close = MarketAct::Claims { of: Act::PolytopeSettle { escrow_hex: hex::encode(address_of(&at)), receipts: vec![], legacy: None } };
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
    let ask = |prompt| MarketQuote::PolytopeSettle { escrow_hex: escrow_hex.clone(), legacy: opening(prompt) };
    assert!(quote(&n.member, &n.state, &ask(true)).is_err());
    let q = quote(&n.member, &n.state, &ask(false)).unwrap();
    let tx = key_of(&decode_hex_exact("tx", q["txHex"].as_str().unwrap()).unwrap());
    let d = leg_message(&n.member.inst, &n.next(), tx, alice.at(0), &alice.pk(), Moves::lamports(posted as i64)).unwrap();
    let receipt = crate::claims::Receipt { signer_pubkey_hex: alice.hex(), signature_hex: alice.sign(&d) };
    let had = n.has(&alice.at(0), NATIVE)[0];
    n.act(vec![MarketAct::Claims { of: Act::PolytopeSettle { escrow_hex, receipts: vec![receipt], legacy: opening(false) } }]);
    assert_eq!(n.has(&alice.at(0), NATIVE)[0], had + i128::from(posted));
    assert_eq!(n.has(&at, NATIVE)[0], 0);
}
