// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sign with the localnet house. Every debit and every bearer cell is checked
//! against the certified account opening, separately from the desk's receipt.
use super::*;
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, AutopoieticMove, lp_kind};
use panzk_zkvm::solana_squared::dark_ladder::{
    DarkLadderLeg, DarkLadderMove, DarkLadderVault, read_ladder_vault, vault_commitment, write_ladder_vault,
};
use panzk_zkvm::solana_squared::polytope_margin::settlement::Cover;
use panzk_zkvm::solana_squared::step::{OwingPort, StepRightsBook, narrow, short};
use solana_squared_node::claims::{Act, ClaimsConfig, Destinations, Payer, Receipt, Receiver, Shape};
use solana_squared_node::markets::{MarketAct, Markets, MarketsEnv, holding};
use solana_squared_node::outcomes::{Asks, Reads, Watch};

const FEE: u64 = 5_000;
const NO_MARKET_PROOF: &str = "the batch proof cannot settle this action";

/// Proof genesis has no spendable demo purse. Exercise refusal on the
/// live network and check that no batch moved the ledger.
fn takers_only(n: &Net) -> bool {
    let network = n.m().cipherclerk_network_json().unwrap();
    assert_eq!(network["settledBy"], "proof");
    assert_eq!(network["mosaicVenues"], true);
    let cfg = n.m().genesis_markets.as_ref().unwrap();
    cfg.proof_shapes.is_some() && cfg.house_lamports == 0
}

fn signature(sk: &SigningKey, message: &[u8]) -> String {
    hex::encode(sk.sign(message).to_bytes())
}

fn commitment(s: &Shown) -> Root {
    narrow(&s.account.as_vk().unwrap().commitment).unwrap()
}

fn check_right(n: &Net, home: Root, kind: u64, holder: Root, amount: i64) {
    for (owner, balance) in [(holder, amount), (home, -amount)] {
        let port = OwingPort { home, kind, owner };
        let a = n.shown(&port.key());
        assert_eq!(a.account.as_vk().unwrap().vk, wide(&port.vk()));
        assert_eq!(commitment(&a), [balance as u64, owner[1], owner[2], owner[3]]);
    }
}

/// Independently reconstruct the transaction and rights vector before signing.
fn bearer(n: &Net, sk: &SigningKey, mut of: Act, home: Root, moves: Moves, kind: u64, units: i64) -> Value {
    let quote = n.quote(json!({"venue":"bearer_trade", "of":of}));
    let (salt, payer) = match &mut of {
        Act::DealerTrade { salt, payer, .. } | Act::AutopoieticVenue { salt, payer, .. } => (*salt, payer),
        _ => unreachable!(),
    };
    let key = holding(&addr(sk), 0);
    let before = n.shown(&key);
    let mut rights = StepRightsBook::default();
    rights.issue(home, kind, key, units).unwrap();
    let tx = tx_of(&salt, &[], [key, home].into_iter().chain(rights.keys()));
    let claim = Claim::Leg { tx, key, commitment: commitment(&before), moves, before: commitment(&before),
        vk: vk_of(&VkDesc::Signer(addr(sk))), nonce: before.nonce, slot: n.still().1 };
    let message = rights.message(&n.inst, &claim).unwrap();
    assert_eq!(quote["tx"], hex_of(&tx));
    assert_eq!(quote["message_hex"], hex::encode(message));
    assert_eq!(quote["lamports"], moves.lamports.to_string());
    assert_eq!(quote["amount"], moves.amount.to_string());
    assert_eq!(quote["rights"][0]["change"], units.to_string());
    let Payer::Account { signature_hex, .. } = payer else { unreachable!() };
    *signature_hex = signature(sk, &message);
    let receipt = n.claim(of);
    let after = n.shown(&key);
    assert_eq!(after.nonce, before.nonce + 1);
    assert_eq!(after.holds(NATIVE) - before.holds(NATIVE), i128::from(moves.lamports));
    if moves.asset != NATIVE {
        assert_eq!(after.holds(moves.asset) - before.holds(moves.asset), i128::from(moves.amount));
    }
    receipt
}

fn account(sk: &SigningKey) -> Payer {
    Payer::Account { signer_pubkey_hex: hex::encode(addr(sk)), signature_hex: String::new() }
}

#[test]
fn spline_dealer_quote_and_bearer_inventory_only_with_proved_writes() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    n.still();
    let house = n.key("house.key");
    let claims = n.get("/claims");
    if takers_only(&n) {
        let markets = claims["claims"].as_array().unwrap();
        assert!(markets.iter().all(|c| c["dealer"].is_null()));
        let p = n.m().genesis_pool.as_ref().unwrap();
        let mut of = ClaimsConfig::standard([p.pool_lamports, p.pool_tokens]).into_iter().find(|c| c.dealer.is_some()).unwrap();
        of.name = "A new dealer".into();
        n.reject(MarketAct::Claims { of: Act::Open { of } }, NO_MARKET_PROOF);
        return;
    }
    let c = claims["claims"].as_array().unwrap().iter()
        .find(|c| c["dealer"]["nurbsDensity"].as_array().is_some_and(|v| !v.is_empty())).unwrap();
    let market = root(&c["of"]["address"]);
    let (home, d) = (root(&c["dealer"]["address"]), &c["dealer"]);
    let prices = d["pricesQ62"].as_array().unwrap();
    assert_eq!(d["dutchBookFree"], true);
    assert_eq!(prices.iter().map(num).sum::<u64>(), 1 << 62);
    let receive = vec![0; prices.len()];
    let mut deliver = receive.clone();
    deliver[1] = 100_000;
    let q = n.quote(json!({"venue":"scoring_dealer","address":hex_of(&market),"receive":receive,"deliver":deliver}));
    assert_eq!(q["current"], *d);
    let cost = num(&q["netLamportsIntoDealer"]);
    assert!(cost > 0);
    let trade = |limit| Act::DealerTrade { market, receive: receive.clone(), deliver: deliver.clone(),
        max_cost: Some(limit), min_payout: None, salt: n.salt(), payer: account(&house), fee: FEE };
    n.reject(MarketAct::Claims { of: trade(cost - 1) }, &format!("dealer cost {cost} exceeds max_cost"));
    let was = n.shown(&home).lamports;
    let r = bearer(&n, &house, trade(cost), home, Moves::lamports(-((cost + FEE) as i64)), 1, 100_000);
    for field in ["dealer", "debit", "fee", "netLamportsIntoDealer"] {
        assert_eq!(r[field], q[field], "{field}");
    }
    assert_eq!(r["inventory"], q["inventoryAfter"]);
    assert_eq!(r["potential"], q["potentialAfter"]);
    assert_eq!(n.shown(&home).lamports, was + cost);
    check_right(&n, home, 1, holding(&addr(&house), 0), 100_000);
    assert!(n.get("/claims")["claims"].as_array().unwrap().iter().any(|c| c["dealer"] == r["view"]));
}

#[test]
fn ladder_post_sweep_and_signed_tap_only_with_proved_writes() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    n.still();
    let sk = if takers_only(&n) {
        let signer = user(94);
        n.open_account(&signer);
        signer
    } else {
        n.key("house.key")
    };
    let owner = addr(&sk);
    let key = holding(&owner, 0);
    let cfg = n.m().genesis_markets.as_ref().unwrap();
    let e = MarketsEnv::of(cfg).unwrap();
    let home = e.dark_ladder;
    let ladder_root = |vault: &DarkLadderVault| {
        if e.ladder_shape.is_some() {
            panzk_zkvm::solana_squared::venue_circuit::general::ladder_commitment(&e.dark_ladder_key, vault).unwrap()
        } else {
            short(&vault_commitment(vault))
        }
    };
    let mut vault = Markets::genesis(&e, cfg).unwrap().dark_ladder;
    let price = vault.book[0].price - 1;
    let lot = e.dark_ladder_key.lot_size;
    let initial = n.shown(&key);
    for action in [DarkLadderMove::PostBin { owner, price, lots: 2 },
                   DarkLadderMove::Sweep { delta_lots: 1 },
                   DarkLadderMove::TapOut { owner, price: Some(price) },
                   DarkLadderMove::TapOut { owner, price: Some(price) }] {
        let mut bytes = Vec::new();
        write_ladder_vault(&mut bytes, &vault);
        assert_eq!(&bytes[..4], b"DLV2");
        let mut wire = bytes.as_slice();
        assert_eq!(read_ladder_vault(&mut wire).unwrap(), vault);
        assert!(wire.is_empty());
        let (from, lp) = (n.shown(&key), n.shown(&home));
        assert_eq!(commitment(&lp), ladder_root(&vault));
        let leg = DarkLadderLeg { key: e.dark_ladder_key, before: vault, action, signature: None };
        let (after, cash, tokens, _) = leg.step().unwrap();
        let (slot, salt) = (n.still().1, n.salt());
        let tap = matches!(leg.action, DarkLadderMove::TapOut { .. });
        let tx = tx_of(&salt, &[], if tap { [home, key] } else { [key, home] }.into_iter());
        let asset = if tokens == 0 { NATIVE } else { e.asset };
        let moves = Moves { lamports: -cash as i64 - FEE as i64, asset, amount: -tokens as i64 };
        let msg = n.leg(&tx, &key, &from, &vk_of(&VkDesc::Signer(owner)), &commitment(&from), moves, from.nonce, slot);
        let sig = signature(&sk, &wide(&msg));
        let pk = hex::encode(owner);
        match leg.action {
            DarkLadderMove::ClearFlow { .. } => unreachable!(),
            DarkLadderMove::PostBin { .. } => {
                let post = MarketAct::DarkLadderPost { owner_key: key, signer_pubkey_hex: pk, price, lots: 2,
                    salt, fee: FEE, signature_hex: sig };
                if takers_only(&n) {
                    n.reject(post, "the dark ladder proof covers sweeps only");
                    return;
                }
                let r = n.market(post);
                assert_eq!(num(&r["tokensDeposited"]), 2 * lot);
                assert_eq!(after.book[0].owner, owner);
            }
            DarkLadderMove::Sweep { .. } => {
                let q = n.quote(json!({"venue":"dark_ladder","delta_lots":1}));
                let sweep = |cap| MarketAct::DarkLadderSweep { owner_key: key, signer_pubkey_hex: pk.clone(), delta_lots: 1,
                    max_quote: Some(cap), min_quote: None, salt, fee: FEE, signature_hex: sig.clone() };
                n.reject(sweep(price - 1), "dark ladder sweep quote exceeds max_quote");
                let r = n.market(sweep(price));
                assert_eq!(num(&r["netQuoteIntoVault"]), price);
                assert_eq!(r["certValid"], true);
                for k in ["cursorBefore","cursorAfter","netBaseOut","netQuoteIntoVault","boundaryPrice","cost","discount"] {
                    assert_eq!(r[k], q[k], "{k}");
                }
            }
            DarkLadderMove::TapOut { .. } => {
                let m = Moves { lamports: cash as i64, asset, amount: tokens as i64 };
                let msg = n.leg(&tx, &home, &lp, &vk_of(&VkDesc::DarkLadder(e.dark_ladder_key)),
                    &ladder_root(&after), m, lp.nonce, slot);
                let r = n.market(MarketAct::DarkLadderTapOut { owner_key: key, signer_pubkey_hex: pk, price: Some(price),
                    salt, fee: FEE, lp_signature_hex: signature(&sk, &wide(&msg)), account_signature_hex: sig });
                assert_eq!([num(&r["quoteOut"]), num(&r["tokensOut"])], if cash < 0 { [price, 0] } else { [0, lot] });
            }
        }
        let (paid, settled) = (n.shown(&key), n.shown(&home));
        assert_eq!(paid.holds(NATIVE), from.holds(NATIVE) - cash - i128::from(FEE));
        assert_eq!(paid.holds(e.asset), from.holds(e.asset) - tokens);
        assert_eq!(settled.holds(NATIVE), lp.holds(NATIVE) + cash);
        assert_eq!(settled.holds(e.asset), lp.holds(e.asset) + tokens);
        assert_eq!(commitment(&settled), ladder_root(&after));
        vault = after;
    }
    assert_eq!(n.shown(&key).lamports, initial.lamports - 4 * FEE);
    assert_eq!(n.shown(&key).holds(e.asset), initial.holds(e.asset));
    assert_eq!(n.get("/markets")["darkLadder"]["totalLots"], 4);
}

#[test]
fn lp_gauge_burn_after_a_fee_paying_trade_only_with_proved_writes() {
    use solana_squared_node::demo_seed::{SeedDemoArgs, seed_demo};
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    n.still();
    assert_eq!(n.get("/markets")["autopoieticVenues"], json!([]));
    // The seeder submits LockShieldedLp, Endow and TradeWithFeeSplit in
    // separate certified batches using the house account.
    let mut args = SeedDemoArgs::for_localnet(&n.of.dir);
    args.no_agent = true;
    args.seed_flow_maker = false;
    let seeded = seed_demo(&args).unwrap().markets;
    if takers_only(&n) {
        assert_eq!(seeded.autopoietic_venues, 0);
        assert_eq!(n.get("/markets")["autopoieticVenues"], json!([]));
        // The taker pool exists, but it cannot debit a native signing key to fund a gauge.
        use panzk_zkvm::solana_squared::fission::{Ask, Order};
        let e = MarketsEnv::of(n.m().genesis_markets.as_ref().unwrap()).unwrap();
        let signer = user(95);
        n.open_account(&signer);
        let owner_key = holding(&addr(&signer), 0);
        n.deposit(&address_of(&owner_key), 1_000_000);
        let account = n.shown(&owner_key);
        let until = n.still().1;
        let order = Order { pool: wide(&e.clmm), asset: e.asset, ask: Ask { sell: false, amount: 100_000, least: 1 }, fee: FEE, until };
        let digest = order.signed_digest(&n.inst, &owner_key, account.nonce);
        n.reject(MarketAct::Order {
            venue: e.clmm, owner_key, signer_pubkey_hex: hex::encode(addr(&signer)), sell: false,
            amount: 100_000, least: 1, limit: None, fee: FEE, until, once: None, signature_hex: signature(&signer, &digest),
        }, "sign the order with the one-time key");
        return;
    }
    assert_eq!(seeded.autopoietic_venues, 1);
    n.still();
    let sk = n.key("house.key");
    let holder = holding(&addr(&sk), 0);
    let venue = &n.get("/markets")["autopoieticVenues"][0];
    let home = root(&venue["address"]);
    let query = json!({"venue":"autopoietic_venue","address":hex_of(&home),"opening":true});
    let mut leg = AutopoieticLeg::from_bytes(&unhex(&n.quote(query.clone())["opening"])).unwrap();
    let epoch = leg.before.vault.cohorts[0].epoch;
    let shares = 32;
    let mut ask = query.clone();
    ask["position"] = json!({"epoch":epoch,"shares":shares});
    let q = n.quote(ask);
    assert_eq!(&q["venue"], venue);
    assert_eq!(num(&venue["totalShares"]), 64);
    assert_eq!(commitment(&n.shown(&home)), short(&leg.before.commitment()));
    check_right(&n, home, lp_kind(epoch), holder, 64);
    let p = &q["position"];
    assert!(num(&q["epoch"]) > epoch && p["unlocked"] == true);
    let (fees, reward) = (num(&p["claimableFees"]), num(&p["claimableReward"]));
    assert!(fees > 0 && reward > 0);
    let burn = |l: &AutopoieticLeg| Act::AutopoieticVenue {
        leg_hex: hex::encode(l.to_bytes()), salt: n.salt(), payer: account(&sk), fee: FEE,
    };
    leg.action = AutopoieticMove::BurnShieldedLp { epoch: num(&q["epoch"]), shares };
    n.reject(MarketAct::Claims { of: burn(&leg) }, "shares of an epoch that is not over");
    leg.action = AutopoieticMove::BurnShieldedLp { epoch, shares };
    let moves = Moves { lamports: (num(&p["quote"]) + fees) as i64 - FEE as i64, asset: leg.key.base,
        amount: (num(&p["baseLots"]) * leg.key.lot_size + reward) as i64 };
    let r = bearer(&n, &sk, burn(&leg), home, moves, lp_kind(epoch), -(shares as i64));
    let next = n.quote(query);
    assert_eq!(r["next_leg_hex"], next["opening"]);
    assert_eq!(num(&r["depth"]), 32);
    let opened = AutopoieticLeg::from_bytes(&unhex(&next["opening"])).unwrap();
    assert_eq!(commitment(&n.shown(&home)), short(&opened.before.commitment()));
    check_right(&n, home, lp_kind(epoch), holder, 32);
    n.reject(MarketAct::Claims { of: burn(&leg) }, "stale venue opening");
}

#[test]
fn two_market_margin_pays_claimant_and_refunds_owner_only_with_proved_writes() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    let owner = n.key("house.key");
    let claimant = user(92);
    n.open_account(&claimant);
    let from = n.still().1 + 4;
    let q = 1_000_000u64;
    let opening = |cut| Act::Open { of: ClaimsConfig {
            name: format!("Pool price above {cut}"), reads: Reads::TokensForSol,
            shape: Shape::Ranges { cuts: vec![cut] }, legs: vec!["Below".into(), "Above".into()],
            q, watch: Watch { from, every: 1, count: 1, asks: Asks::Last },
            given: None, rule_hex: None, dealer: None, deadline: from + 8,
    } };
    if takers_only(&n) {
        n.reject(MarketAct::Claims { of: opening(1) }, NO_MARKET_PROOF);
        return;
    }
    let markets: Vec<_> = [1, 2].into_iter().map(|cut| root(&n.claim(opening(cut))["address_hex"])).collect();
    let receiver = |k: &SigningKey| Receiver::Account { signer_pubkey_hex: hex::encode(addr(k)) };
    let destinations = Destinations { claimant: receiver(&claimant), refund: receiver(&owner) };
    let coef = vec![vec![-2i64, -1], vec![-1, -1]];
    let salt = n.salt();
    let quote = n.quote(json!({"venue":"portfolio_margin","markets":markets,"coef":coef,"prompt":false,
        "salt":salt,"destinations":destinations}));
    let cert_hex = text(&quote["certHex"]).to_string();
    let posted = num(&quote["posted"]);
    assert_eq!(posted, 3*q);
    let key = holding(&addr(&owner), 0);
    let at = Cover { owner: key, markets: markets.clone(), posted, separable_collateral: num(&quote["separableCollateral"]),
        cert_digest: *blake3::hash(&unhex(&quote["certHex"])).as_bytes(), bands_sets: None,
        position: root(&quote["positionHex"]) }.escrow().address();
    let tx = tx_of(&salt, &[], [key, at].into_iter());
    let before = n.shown(&key);
    let msg = n.leg(&tx, &key, &before, &vk_of(&VkDesc::Signer(addr(&owner))), &commitment(&before),
        Moves::lamports(-((posted + FEE) as i64)), before.nonce, n.still().1);
    let payer = Payer::Account { signer_pubkey_hex: hex::encode(addr(&owner)), signature_hex: signature(&owner, &wide(&msg)) };
    let locked = n.claim(Act::PolytopeCover { markets, coef, prompt: false, posted, cert_hex, bands_proof_hex: None,
        bands_sets: None, destinations: Some(destinations), salt, payer, fee: FEE });
    assert_eq!(locked["escrow"], hex_of(&at));
    assert_eq!(n.shown(&at).lamports, posted);
    assert_eq!(n.shown(&key).lamports, before.lamports - posted - FEE);
    let settle = |receipts| Act::PolytopeSettle { escrow_hex: hex_of(&at), receipts, legacy: None, only: None };
    n.reject(MarketAct::Claims { of: settle(vec![]) }, "unresolved");
    // Advance the local ledger with real batches until the observation is final.
    for id in 100..105 {
        if n.still().1 > from + 2 { break; }
        n.open_account(&user(id));
    }
    let plan = n.quote(json!({"venue":"polytope_settle","escrow_hex":hex_of(&at)}));
    assert_eq!([num(&plan["liabilityOwed"]), num(&plan["excessCollateralRefund"])], [2*q, q]);
    let receipts: Vec<_> = plan["accounts"].as_array().unwrap().iter().map(|r| {
        let (sk, amount) = if root(&r["address"]) == key { (&owner, q) } else { (&claimant, 2*q) };
        let k = holding(&addr(sk), 0);
        let a = n.shown(&k);
        let digest = n.leg(&root(&plan["txHex"]), &k, &a, &vk_of(&VkDesc::Signer(addr(sk))), &commitment(&a),
            Moves::lamports(amount as i64), a.nonce, n.still().1);
        assert_eq!(r["address"], hex_of(&k));
        assert_eq!(num(&r["lamports"]), amount);
        assert_eq!(r["messageHex"], hex::encode(wide(&digest)));
        Receipt { signer_pubkey_hex: hex::encode(addr(sk)), signature_hex: signature(sk, &wide(&digest)) }
    }).collect();
    assert_eq!(receipts.len(), 2);
    n.reject(MarketAct::Claims { of: settle(receipts[..1].to_vec()) }, "one signed receipt");
    let r = n.claim(settle(receipts.clone()));
    assert_eq!(r["settled"], true);
    assert_eq!(n.shown(&at).lamports, 0);
    assert_eq!(n.shown(&key).lamports, before.lamports - 2*q - FEE);
    assert_eq!(n.shown(&account_of(&claimant)).lamports, 2*q);
    n.reject(MarketAct::Claims { of: settle(receipts) }, "already settled");
}
