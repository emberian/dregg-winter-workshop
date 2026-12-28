// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sign with the localnet wallet. Every debit and every bearer cell is checked
//! against the certified account opening, separately from the desk's receipt.
use super::*;
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, lp_kind};
use panzk_zkvm::solana_squared::polytope_margin::settlement::Cover;
use panzk_zkvm::solana_squared::step::{OwingPort, StepRightsBook, narrow};
use solana_squared_node::claims::{Act, ClaimsConfig, Destinations, Payer, Receipt, Receiver, Shape};
use solana_squared_node::markets::{MarketAct, MarketsEnv, holding};
use solana_squared_node::outcomes::{Asks, Reads, Watch};

const FEE: u64 = 5_000;
const NOT_BASE: &str = "a single canonical Base WETH/USDC observation is required";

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
        let mut of = ClaimsConfig::standard([p.pool_lamports, p.pool_tokens]).into_iter()
            .find(|c| c.dealer.is_some() && matches!(c.shape, Shape::Ranges { .. })).unwrap();
        // Neither the display name nor adding a dealer changes the market key.
        of.name = "A new dealer".into();
        n.reject(MarketAct::Claims { of: Act::Open { of: of.clone() } }, "is open on the same terms");
        // A different observation really is a new market. A proved dealer fill
        // does not authorize creating a new local price feed.
        of.watch.from += 1;
        n.reject(MarketAct::Claims { of: Act::Open { of } }, NOT_BASE);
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

/// Build the venue from the manifest and follow the trades ourselves. The
/// gateway's opening must match both this replay and the settled proof key.
fn gauge(n: &Net, home: Root, vk: Root, leg: &AutopoieticLeg) -> Shown {
    use panzk_zkvm::solana_squared::venue_circuit::general::autopoietic as lp;
    let q = n.quote(json!({"venue":"autopoietic_venue","address":hex_of(&home),"opening":true}));
    assert_eq!(q["opening"], hex::encode(leg.to_bytes()));
    assert_eq!(q["venue"], n.get("/markets")["autopoieticVenues"][0]);
    assert_eq!(q["venue"]["proofMode"], "l1_proof");
    assert_eq!(q["venue"]["l1Proved"], true);
    assert_eq!(num(&q["venue"]["totalShares"]), leg.before.vault.depth());
    let shown = n.shown(&home);
    let a = shown.account.as_vk().unwrap();
    assert_eq!((a.vk, a.floor), (wide(&vk), None));
    assert_eq!(commitment(&shown), lp::commitment(&leg.key, &leg.before).unwrap());
    shown
}

#[test]
fn lp_gauge_burn_after_a_fee_paying_trade_only_with_proved_writes() {
    use super::shared_book::{Trader, inventory};
    use panzk_zkvm::solana_squared::{
        autopoietic_venue::{AutopoieticMove as Move, Route},
        fission::{Ask, Order},
        venue_circuit::general::autopoietic as lp,
    };
    use solana_squared_node::{
        demo_seed::{SeedDemoArgs, seed_demo},
        markets::{Markets, bearer::{Action, Order as VenueOrder}},
    };

    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    n.still();
    assert!(takers_only(&n));
    let cfg = n.m().genesis_markets.as_ref().unwrap();
    let e = MarketsEnv::of(cfg).unwrap();
    let genesis = Markets::genesis(&e, cfg).unwrap();
    assert_eq!(genesis.venues.len(), 1);
    let (&home, initial) = genesis.venues.first_key_value().unwrap();
    let mut leg = (**initial).clone();
    let vk = lp::registration(&leg.key, e.bearer_shapes.unwrap()[0]).unwrap().bound_vk();
    let empty = gauge(&n, home, vk, &leg);
    assert_eq!((empty.nonce, empty.lamports, empty.holds(e.asset), leg.before.vault.depth()), (0, 0, 0, 0));

    // The seeder counts the registered venue. It cannot spend a demo purse.
    let mut args = SeedDemoArgs::for_localnet(&n.of.dir);
    args.no_agent = true;
    args.seed_flow_maker = false;
    let seeded = seed_demo(&args).unwrap().markets;
    assert_eq!((seeded.autopoietic_venues, seeded.polytope_covers), (1, 0));
    assert_eq!(gauge(&n, home, vk, &leg).account, empty.account);

    // Even a funded Ed25519 account cannot use the proved taker pool.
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

    let who = Trader::funded(&n, 410_000_000);
    let bought = inventory(&n, &who, e.asset);
    let epoch = n.still().1 / leg.key.epoch_slots;
    let kind = lp_kind(epoch);
    let mut venue = empty;
    for action in [
        Action::Lock { shares: 64, open_at: Some(1) },
        Action::Endow { amount: 2_000_000 },
        Action::Trade { delta_lots: 2 },
        Action::Burn { epoch, shares: 32 },
    ] {
        let slot = n.still().1;
        let before = who.account(&n);
        let order = VenueOrder { address: hex_of(&home), owner_key: who.at, number: before.nonce,
            fee: FEE, until: slot + 5, action: action.clone() };
        // Start one bin in, with 64 bids at 100,000 and two bins of asks.
        // Buying two lots at 120,000 costs 4,801 in fees. The prover gets
        // 720, the keeper pot 240 less the rebate, and the shares 3,841.
        let (movement, cash, tokens, units): (_, i64, i64, i64) = match action {
            Action::Lock { shares, open_at } =>
                (Move::LockShieldedLp { shares, open_at }, -6_400_000, -12_800_000, 64),
            Action::Endow { amount } => (Move::Endow { amount }, 0, -2_000_000, 0),
            Action::Trade { delta_lots } => (Move::TradeWithFeeSplit { route: Route::Ladder { delta_lots } },
                -244_801 + slot.min(10) as i64, 200_000, 0),
            Action::Burn { epoch, shares } => {
                let q = n.quote(json!({"venue":"autopoietic_venue","address":order.address,
                    "opening":true,"position":{"epoch":epoch,"shares":shares}}));
                assert_eq!(q["opening"], hex::encode(leg.to_bytes()));
                assert_eq!(num(&q["quoteSlot"]), slot);
                let p = &q["position"];
                assert_eq!(p["unlocked"], true);
                assert_eq!(["baseLots","quote","fees","patronage","claimableFees","claimableReward"].map(|k| num(&p[k])),
                    [63, 3_320_000, 1_920, 50, 1_920, 50]);
                assert_eq!(["feePot","rewardPot","proverPot","keeperPot"].map(|k| num(&q[k])),
                    [3_841, 100, 720, 240 - leg.before.gauge.last_batch.min(10)]);
                println!("LP redemption at slot {slot}: {p}");
                let early = VenueOrder { action: Action::Burn { epoch: slot / leg.key.epoch_slots, shares }, ..order.clone() };
                n.reject(MarketAct::VenueOrder { order: early, signature_hex: String::new() }, "shares of an epoch that is not over");
                (Move::BurnShieldedLp { epoch, shares }, 3_321_920, 6_300_050, -32)
            }
            _ => unreachable!(),
        };
        let cash = cash - FEE as i64;
        let replay = leg.before.step_at(wide(&home), &leg.key, slot, &movement, &n.inst, &Default::default()).unwrap();
        let q = n.quote(json!({"venue":"venue_order","order":order}));
        assert_eq!(q["proofMode"], "l1_proof");
        assert_eq!(q["home"], order.address);
        assert_eq!(q["holder"], hex_of(&who.at));
        assert_eq!(["nonce","slot","until","asset"].map(|k| num(&q[k])), [before.nonce, slot, order.until, e.asset]);
        assert_eq!(q["lamports"], cash.to_string());
        assert_eq!(q["amount"], tokens.to_string());
        let rights = if units == 0 {
            assert_eq!(q["rights"], json!([]));
            vec![]
        } else {
            let cell = OwingPort { home, kind, owner: who.at };
            assert_eq!(q["rights"], json!([{"kind":kind.to_string(),"asset":cell.asset().to_string(),
                "balance":leg.before.vault.depth().to_string(),"change":units.to_string()}]));
            vec![(kind.to_string(), units.to_string())]
        };
        // The extension derives the transaction and digest from reviewed
        // quantities, including the epoch-specific change, never a node digest.
        let what = json!({"venue":{"venue":order.address,"number":order.number.to_string(),"cash":cash.to_string(),
            "asset":e.asset.to_string(),"tokens":tokens.to_string(),"rights":rights}});
        let signed = who.sign(before.nonce, what, 0, order.until, n.salt());
        assert_eq!(signed["tx"], q["tx"]);
        assert_eq!(signed["uses"][0]["digest"], q["message_hex"]);
        let act = MarketAct::VenueOrder { order, signature_hex: text(&signed["auth"][0]).to_owned() };
        if units < 0 {
            // Same owner, live nonce and a valid smaller redemption. The
            // signature for 32 shares must not authorize even 31 of them.
            let mut changed = act.clone();
            let MarketAct::VenueOrder { order, .. } = &mut changed else { unreachable!() };
            order.action = Action::Burn { epoch, shares: 31 };
            n.reject(changed, "Refused");
        }
        let r = n.market(act.clone());
        assert_eq!(r["proofMode"], "l1_proof");
        assert_eq!(r["address"], hex_of(&home));
        assert_eq!(r["tx"], signed["tx"]);
        leg.before = replay.after;
        let next = gauge(&n, home, vk, &leg);
        let after = who.account(&n);
        assert_eq!((after.nonce, next.nonce), (before.nonce + 1, venue.nonce + 1));
        assert_eq!(after.holds(NATIVE) - before.holds(NATIVE), i128::from(cash));
        assert_eq!(after.holds(e.asset) - before.holds(e.asset), i128::from(tokens));
        assert_eq!(next.holds(NATIVE) - venue.holds(NATIVE), -i128::from(cash) - i128::from(FEE));
        assert_eq!(next.holds(e.asset) - venue.holds(e.asset), -i128::from(tokens));
        check_right(&n, home, kind, who.at, leg.before.vault.depth() as i64);
        println!("LP {action:?} slot={slot} cash={cash} tokens={tokens} shares={} wallet=({}, {}) venue=({}, {})",
            leg.before.vault.depth(), after.lamports, after.holds(e.asset), next.lamports, next.holds(e.asset));
        venue = next;
        if units < 0 { n.reject(act, "wrong holder nonce"); }
    }
    assert_eq!(leg.before.vault.depth(), 32);
    assert_eq!(who.account(&n).holds(e.asset) + venue.holds(e.asset), i128::from(bought));
    assert_eq!(num(&n.get("/state")["ledgerFees"]), 5 * FEE);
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
        for cut in [1, 2] {
            n.reject(MarketAct::Claims { of: opening(cut) }, NOT_BASE);
        }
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
