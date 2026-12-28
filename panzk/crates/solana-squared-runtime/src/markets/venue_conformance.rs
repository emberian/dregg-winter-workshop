// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the same JSON and claim codecs as the market gateway. Net also
//! replays the batch as a member and checks every leg against the receiver.
use super::*;
use super::tests::{Net, User};
use crate::claims::{Act, Bearer, Payer};
use crate::demo_seed::market_seed::venue;
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, AutopoieticMove as Move, Route, lp_kind, lp_sub_asset};
use panzk_zkvm::solana_squared::bounty::KernelPayout;
use panzk_zkvm::solana_squared::step::OwingPort;

fn ask(n: &Net, body: Value) -> Result<Value, String> {
    quote(&n.member, &n.state, &serde_json::from_value(body).unwrap())
}

fn signed_act(n: &Net, u: &User, l: &AutopoieticLeg, salt: Root, pool: Option<Bearer>) -> Result<MarketAct, String> {
    let mut of = json!({
        "do": "autopoietic_venue", "leg_hex": hex::encode(l.to_bytes()), "salt": salt,
        "payer": Payer::Account { signer_pubkey_hex: u.hex(), signature_hex: String::new() }, "fee": 5000,
    });
    if let Some(p) = pool {
        of["do"] = json!("shielded_lp");
        of["pool"] = json!(p);
    }
    let q = ask(n, json!({"venue":"bearer_trade", "of":of}))?;
    of["payer"]["account"]["signature_hex"] = json!(u.sign(&hex::decode(q["message_hex"].as_str().unwrap()).unwrap()));
    Ok(serde_json::from_value(json!({"act":"claims", "of":of})).unwrap())
}

#[test]
fn venue_ticks_stream_before_tip_and_pay_only_the_improvement_finder() {
    use panzk_zkvm::solana_squared::bounty_hunter::supercompile_slbc_slrn;
    use panzk_zkvm::solana_squared::market_evidence::show_ledger;
    let mut n = Net::new();
    let u = User(n.sequencer.house.clone().unwrap());
    let mut l = venue(n.e()).unwrap();
    let home = short(&l.key.home());
    let mut run = |n: &mut Net, action| {
        l.action = action;
        let a = signed_act(n, &u, &l, [8, n.slot(), 9, 10], None).unwrap();
        let r = n.act(vec![a]);
        l = AutopoieticLeg::from_bytes(&hex::decode(r[0]["next_leg_hex"].as_str().unwrap()).unwrap()).unwrap();
        assert_eq!(l, **n.m().venues.get(&home).unwrap());
        assert!(l.before.gauge.spent <= l.key.epoch_cap);
        l.clone()
    };
    let locked = run(&mut n, Move::LockShieldedLp { shares: 64, open_at: Some(1) });
    let epoch = locked.before.gauge.epoch;
    run(&mut n, Move::Endow { amount: 2_000_000 });
    let traded = run(&mut n, Move::TradeWithFeeSplit { route: Route::Ladder { delta_lots: 2 } });
    let g = &traded.before.gauge;
    // Two lots at bin 1, G = R = 240000, one extra atom charged by the ladder.
    assert_eq!(traded.before.vault.fee_pot, 3841);
    assert_eq!((g.kernel.bounty, g.keeper_pot), (720, 240 - g.last_batch.min(10)));
    let previous = n.state.ledger.clone();
    let tick = run(&mut n, Move::TickGauge);
    // Two slots at 100 * (128 - 64) / 128 after the endowment.
    assert_eq!(tick.before.vault.inc_pot, 100);
    assert!(tick.before.gauge.epoch > epoch);
    let tip = previous.slot;
    let shown = show_ledger(&tick.key.feeds[0].feed, tip, &previous, &|x| n.m().clmm.sides(x)).unwrap();
    let tip_move = |block| Move::ClaimRelayerBounty { feed: 0, block, shown: Box::new(shown.clone()) };
    let mut stale = tick.clone();
    stale.action = tip_move(tip - 1);
    assert!(signed_act(&n, &u, &stale, [0; 4], None).unwrap_err().contains("current finalized tip"));
    let q = ask(&n, json!({"venue":"autopoietic_venue","address":hex::encode(address_of(&home)), "tip":{"feed":0,"block":tip}})).unwrap();
    let before = n.has(&u.at(0), tick.key.reward)[1];
    let relayed = run(&mut n, tip_move(tip));
    let gain = n.has(&u.at(0), tick.key.reward)[1] - before;
    assert!(gain > 0);
    assert_eq!(q["relayer"]["amount"], gain.to_string());
    assert_eq!(relayed.before.gauge.heads[0].block, tip);
    assert!(relayed.before.gauge.endowment >= tick.key.reserve_floor);
    let c = &relayed.before.gauge.kernel;
    let up = supercompile_slbc_slrn(&c.slbc, &c.slrn, &tick.key.kernel.weights).unwrap().unwrap();
    let finder = [17; 32];
    let certificate = up.certificate(&c.slbc, &c.slrn, &finder);
    let submit = |finder| {
        let action = Move::ClaimSupercompileUpgrade {
            slbc: up.slbc.clone(), slrn: up.slrn.clone(), certificate: certificate.clone(), finder,
            salt: [70, 1, 2, 3], payout: KernelPayout::Above,
        };
        let l = AutopoieticLeg { action, ..relayed.clone() };
        MarketAct::Claims { of: Act::VenuePrize { leg_hex: hex::encode(l.to_bytes()) } }
    };
    assert!(n.refused(submit([18; 32])).contains("another finder"));
    let before = n.has(&home, NATIVE)[0];
    let r = n.act(vec![submit(finder)]);
    let paid = before - n.has(&home, NATIVE)[0];
    assert!(paid > 0);
    assert_eq!(r[0]["prize"], paid.to_string());
    assert_eq!(i128::from(n.m().venues[&home].before.gauge.kernel.bounty) + paid, i128::from(c.bounty));
    assert!(n.refused(submit(finder)).contains("stale venue opening"));
}

#[test]
fn venue_shielded_lp_issues_and_burns_the_pool_balance_with_the_reserves() {
    use panzk_zkvm::solana_squared::shielded_amm::{Made, Owned, Shielded, ShieldedKey, owner_of, shield_salt};
    use panzk_zkvm::solana_squared::step::StepRightsBook;
    let mut n = Net::new();
    let u = User(n.sequencer.house.clone().unwrap());
    let mut l = venue(n.e()).unwrap();
    let home = short(&l.key.home());
    let epoch = n.slot() / l.key.epoch_slots;
    let kind = lp_kind(epoch);
    let asset = lp_sub_asset(&wide(&home), epoch);
    let key = ShieldedKey { asset, pool: wide(&home), slack: [0; 2], floor: 1, epoch_slots: 128, out: None };
    let first = Shielded::new(key, n.member.inst, [0; 4], 0).commitment();
    let pool = home_of(&short(&key.digest()), None, &first, 0);
    let sh = Shielded::new(key, n.member.inst, pool, 0);
    let note = DrgPool5Note::standard(note_asset(asset), 64, owner_of(&[9; 32], &[8; 32]), [7; 24]);
    let owner = Owned { note, key: [9; 32], guard: [8; 32] };
    let opening = |units| {
        let mut rights = StepRightsBook::default();
        rights.issue(home, kind, pool, units).unwrap();
        Opening { exits: vec![], keys: [u.at(0), home, pool].into_iter().chain(rights.keys()).collect() }
    };
    let bearer = |m: &Made| Bearer::Pool {
        address: pool, commitment: m.after.commitment(),
        proof_hex: hex::encode(crate::wire::encode_claim_proof(&Proof::Shielded(Box::new(m.leg.clone()))).unwrap()),
    };
    let cell = |n: &Net, owner| OwingPort { home, kind, owner }.balance(&n.state.ledger).unwrap();
    let made = sh.shield(vec![note], 0, opening(64), n.slot()).unwrap();
    l.action = Move::LockShieldedLp { shares: 64, open_at: Some(1) };
    let salt = shield_salt(&[note], 0);
    let start = n.has(&u.at(0), l.key.base);
    n.act(vec![signed_act(&n, &u, &l, salt, Some(bearer(&made))).unwrap()]);
    assert_eq!((cell(&n, pool), cell(&n, home), cell(&n, u.at(0))), (64, -64, 0));
    l = (*n.m().venues[&home]).clone();
    l.action = Move::BurnShieldedLp { epoch, shares: 64 };
    let salt = [62, 8, 9, 10];
    while n.slot() / l.key.epoch_slots == epoch {
        assert!(signed_act(&n, &u, &l, salt, Some(bearer(&made))).unwrap_err().contains("not over"));
        n.act(vec![]);
    }
    let bad = signed_act(&n, &u, &l, salt, Some(bearer(&made))).unwrap();
    assert!(n.refused(bad).contains("wrong pool asset or operation"));
    let open = opening(-64);
    let tx = tx_of(&salt, &[], open.keys.iter().copied());
    let spend = made.after.pay_right(&owner, 64, &tx, [2; 24], n.member.of.profile, [5; 32]).unwrap();
    let paid = made.after.paid_right(spend, 64, salt, open, n.slot()).unwrap();
    let burn = signed_act(&n, &u, &l, salt, Some(bearer(&paid))).unwrap();
    n.act(vec![burn.clone()]);
    assert_eq!((cell(&n, pool), cell(&n, home)), (0, 0));
    assert_eq!(n.has(&u.at(0), l.key.base), [start[0] - 10000, start[1]]);
    assert!(n.refused(burn).contains("stale venue opening"));
}

#[test]
fn funded_root_batch_settles_two_tiers_and_two_goods_or_nothing() {
    use panzk_zkvm::solana_squared::step::claims::stripped;
    use crate::wire::MempoolAction;
    assert_eq!(panzk_zkvm::solana_squared::flow_curve::FLOW_RANK, 25);
    let mut n = Net::new();
    let buyer = User(SigningKey::from_bytes(&[87; 32]));
    let seller = User(n.sequencer.house.clone().unwrap());
    n.batch(&[(address_of(&buyer.at(0)), 1_000_000)], vec![buyer.create()]);
    let book = &n.e().root_book;
    let goods = [n.e().goods[0].asset, n.e().goods[1].asset];
    let mut bid = vec![0u64; book.tiers() * book.channels().len()];
    let mut offer = bid.clone();
    bid[0..2].copy_from_slice(&[2, 1]);
    bid[8..10].copy_from_slice(&[3, 2]);
    offer[4..6].copy_from_slice(&[1, 2]);
    offer[12..14].copy_from_slice(&[4, 1]);
    let orders = json!([{"signer_pubkey_hex":buyer.hex(),"lots":bid}, {"signer_pubkey_hex":seller.hex(),"lots":offer}]);
    let request = |orders: Value| json!({"venue":"root_book_settle", "scale":100, "search_budget":4096, "orders":orders});
    let mut short = orders.clone();
    short[0]["lots"][0] = json!(20_000);
    assert!(ask(&n, request(short)).unwrap_err().contains("cash backing"));
    let mut short = orders.clone();
    short[0]["lots"][4] = json!(1);
    assert!(ask(&n, request(short)).unwrap_err().contains("source-good backing"));
    assert!(ask(&n, request(json!([orders[0], orders[0]]))).unwrap_err().contains("combine"));
    for (field, value) in [("scale", 0), ("search_budget", MAX_ROOT_SEARCH + 1)] {
        let mut invalid = request(orders.clone());
        invalid[field] = json!(value);
        assert!(ask(&n, invalid).is_err());
    }
    let before = n.state.to_bytes();
    let q = ask(&n, request(orders.clone())).unwrap();
    assert_eq!(q["settled"], false);
    assert_eq!(q["legs"].as_array().unwrap().len(), 6);
    let roots = &q["clearing"];
    for field in ["pending", "cleared"] {
        assert_eq!(hex::decode(roots[field].as_str().unwrap()).unwrap().len(), 32);
    }
    assert_ne!(roots["pending"], roots["cleared"]);
    let mut changed = orders.clone();
    changed[0]["lots"][0] = json!(1);
    let other = ask(&n, request(changed)).unwrap();
    assert_ne!(roots["pending"], other["clearing"]["pending"]);
    assert_ne!(roots["cleared"], other["clearing"]["cleared"]);
    let other_message = hex::decode(other["message_hex"].as_str().unwrap()).unwrap();
    let msg = hex::decode(q["message_hex"].as_str().unwrap()).unwrap();
    let submit = |a, b| serde_json::from_value::<MarketAct>(json!({
        "act":"root_book_settle", "orders":orders, "scale":100, "search_budget":4096, "signatures":[a,b]
    })).unwrap();
    assert!(n.refused(submit(seller.sign(&msg), buyer.sign(&msg))).contains("root fill signature"));
    assert!(n.refused(submit(buyer.sign(&other_message), seller.sign(&msg))).contains("root fill signature"));
    assert_eq!(n.state.to_bytes(), before);
    let cash = |n: &Net, u: &User| n.has(&u.at(0), NATIVE)[0];
    let (a, b) = (cash(&n, &buyer), cash(&n, &seller));
    let coins = goods.map(|g| n.has(&seller.at(g), g)[1]);
    let act = submit(buyer.sign(&msg), seller.sign(&msg));
    let batch = n.batch(&[], vec![MempoolAction::Market { act: act.clone() }]);
    let r = batch.results[0].as_ref().unwrap();
    assert_eq!((r["settled"].clone(), r["indicative"].clone()), (json!(true), json!(false)));
    assert_eq!(r["proofMode"], "unproved");
    assert_eq!(q["legs"], r["legs"]);
    assert_eq!(q["clearing"], r["clearing"]);
    let rec = n.m().root_last.as_ref().unwrap();
    assert_eq!(rec.orders, 2);
    assert_eq!(view(&n.member, &n.state)["rootBook"]["lastClear"]["indicative"], false);
    assert_eq!(view(&n.member, &n.state)["rootBook"]["lastClear"]["proofMode"], "unproved");
    assert_eq!(rec.fills, bid.iter().zip(&offer).map(|(x,y)| x+y).collect::<Vec<_>>());
    let total = 3 * rec.prices_num[0] + 5 * rec.prices_num[1];
    assert_eq!(total % rec.prices_denom, 0);
    assert!(total > 0);
    let paid = i128::from(total / rec.prices_denom);
    assert_eq!((cash(&n, &buyer), cash(&n, &seller)), (a - paid, b + paid));
    for (i, g) in goods.into_iter().enumerate() {
        let qty = [3, 5][i];
        assert_eq!((n.has(&buyer.at(g), g)[1], n.has(&seller.at(g), g)[1]), (qty, coins[i] - qty));
    }
    let i = batch.proofs.iter().position(|p| matches!(p, Proof::RootFill(_))).unwrap();
    let claims = &batch.batch.claims()[i..i+6];
    let proofs = &batch.proofs[i..i+6];
    // Even a balanced pair of cash legs is not an authorization to leave out the goods.
    let check = |c: &[Claim], p: &[Proof]| stripped(&n.member.world, &n.member.of, c, p);
    assert!(check(claims, &[]).is_err());
    for omitted in 0..proofs.len() {
        let mut missing = proofs.to_vec();
        missing.remove(omitted);
        assert!(check(claims, &missing).is_err());
        let mut stale = proofs.to_vec();
        let Proof::RootFill(fill) = &mut stale[omitted] else { unreachable!() };
        fill.signature[0] ^= 1;
        assert!(check(claims, &stale).is_err());
    }
    assert!(check(&claims[..2], &proofs[..2]).unwrap_err().contains("truncated"));
    let mut altered = claims.to_vec();
    altered.swap(2, 3);
    assert!(check(&altered, proofs).is_err());
    let mut shortened = proofs[..2].to_vec();
    for p in &mut shortened {
        if let Proof::RootFill(f) = p { f.count = 2; }
    }
    assert!(check(&claims[..2], &shortened).unwrap_err().contains("signature"));
    let settled = n.state.to_bytes();
    assert!(n.refused(act).contains("root fill signature"));
    assert_eq!(n.state.to_bytes(), settled);
}

#[test]
fn q62_lean_boundaries_and_hull_payoff_columns() {
    use panzk_zkvm::solana_squared::autopoietic_venue::{buy_in, earned};
    use panzk_zkvm::solana_squared::scoring_dealer::{HullAtom, Q62_ONE, check_hull_price_cert, check_hull_price_cert_ulp, dispersion_fee};
    let q = u128::from(Q62_ONE);
    for (sum, floor, ceil) in [(q - 1, 2, 3), (q, 3, 3), (q + 1, 3, 4)] {
        assert_eq!(earned(sum, 0, 3).unwrap(), floor);
        assert_eq!(buy_in(sum, 0, 3).unwrap(), ceil);
    }
    for (n, fee) in [(49, 0), (50, 1), (51, 1)] {
        assert_eq!(dispersion_fee(120, 80, 10_000, &[n, 0]).unwrap(), fee);
        assert_eq!(dispersion_fee(120, 80, 10_000, &[n + 7, 7]).unwrap(), fee);
    }
    let payoff = |x: &i128, j: usize| [(4-x)*(4-x), 2*x*(4-x), x*x][j];
    let atoms = [HullAtom { world: 2, weight: 1 }];
    assert!(check_hull_price_cert(payoff, &[4, 8, 4], 3, &atoms));
    assert!(!check_hull_price_cert(payoff, &[2, 12, 2], 3, &atoms));
    assert!(!check_hull_price_cert(payoff, &[4, 8, 4], 0, &atoms));
    assert!(!check_hull_price_cert_ulp(payoff, &[4, 9, 4], 3, &atoms));
    let n = Net::new();
    let dealer = n.m().claims.values().filter_map(|h| h.dealer.as_ref()).find(|d| d.nurbs.is_some()).unwrap();
    let v = dealer.view(&n.member, &n.state.ledger);
    let parse = |x: &Value| x.as_str().unwrap().parse::<u128>().unwrap();
    let mass = parse(&v["hullMass"]);
    let mut exact = true;
    for (j, p) in v["pricesQ62"].as_array().unwrap().iter().enumerate() {
        let num: u128 = v["hullAtoms"].as_array().unwrap().iter().map(|a| {
            let x = a["world"].as_str().unwrap().parse().unwrap();
            parse(&a["weight"]) * u128::from(dealer.nurbs.as_ref().unwrap().basis(x)[j])
        }).sum();
        assert_eq!(parse(&v["hullNumeratorsQ62"][j]), num);
        let residual = (mass * parse(p)).abs_diff(num);
        assert!(residual < mass);
        exact &= residual == 0;
    }
    assert_eq!(v["pricesQ62Exact"], exact);
}

#[test]
fn dlv2_cursor_and_full_lp_key_survive_only_their_own_opening() {
    let mut n = Net::new();
    let u = User(n.sequencer.house.clone().unwrap());
    let mut raw = Vec::new();
    let v = &n.m().dark_ladder;
    write_ladder_vault(&mut raw, v);
    assert_eq!(&raw[..4], b"DLV2");
    assert_eq!(read_ladder_vault(&mut raw.as_slice()).unwrap(), *v);
    let mut bad = raw.clone();
    bad[16..20].copy_from_slice(&1u32.to_le_bytes());
    assert!(read_ladder_vault(&mut bad.as_slice()).is_none());
    bad = raw.clone();
    bad[36 + 31] ^= 0x80;
    assert!(read_ladder_vault(&mut bad.as_slice()).is_none(), "one bin cannot have two payees");
    for lot in bad[36 + 48..].chunks_exact_mut(48) {
        if lot[32..40] == raw[68..76] { lot[31] ^= 0x80; }
    }
    let changed = read_ladder_vault(&mut bad.as_slice()).unwrap();
    assert_ne!(vault_commitment(v), vault_commitment(&changed));
    let quote = ask(&n, json!({"venue":"dark_ladder","delta_lots":i64::MIN})).unwrap();
    assert_eq!(quote["cursorAfter"], 0);
    let sell = MarketAct::DarkLadderSweep {
        owner_key: u.at(0), signer_pubkey_hex: u.hex(), delta_lots: -1, max_quote: None, min_quote: Some(1),
        salt: [94; 4], fee: 0, signature_hex: String::new(),
    };
    // This local-step fixture has no bound ladder. The signed payout
    // boundary is exercised by dark_ladder_sweeps_close_under_bound_proof_and_reject_tampering.
    assert!(n.e().ladder_shape.is_none());
    assert!(n.refused(sell).contains("the batch proof cannot settle this action"));
}

#[test]
fn polytope_unequal_shares_exhaust_margin_in_both_orders() {
    use panzk_zkvm::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
    use panzk_zkvm::solana_squared::partition_market::{Basis, MarketKey, Outcome};
    use panzk_zkvm::solana_squared::polytope_margin::settlement::{Cover, Destination, Pays, Position, Release, Side};
    let key = MarketKey {
        basis: Basis::Ranges { cuts: vec![10] }, q: 100, opens: 1, deadline: 5, epoch_slots: 1, hall: None,
        rule: Rule::Path(Path {
            feed: Feed::Solana { chain: [0; 32], address: [4; 32], offset: 0 },
            read: Read::Whole(Bits::word(0)), window: Window { start: 1, every: 1, count: 1 }, stat: Stat::Last,
        }),
    };
    let (holder, owner) = ([7; 4], [9; 4]);
    let position = Position { salt: [6; 4], coef: vec![vec![-1, 0]], prompt: false,
        destinations: Some([Destination::Account(holder), Destination::Account(owner)]) };
    let cover = Cover { owner, markets: vec![[8; 4]], posted: 111, separable_collateral: 111,
        bands_sets: None, cert_digest: [2; 32], position: position.digest() };
    let mut release = Release { cover, position, pays: Pays::Both };
    let markets = [(&key, Some(Outcome::Failure))];
    let inst = [6; 4];
    let both = release.plan(&inst, 111, &markets).unwrap();
    assert_eq!(both.accounts, [(holder, 50), (owner, 61)]);
    for (side, i, first) in [(Side::Claim, 0, 50), (Side::Refund, 1, 61)] {
        release.pays = Pays::First(side);
        let a = release.plan(&inst, first, &markets).unwrap();
        assert_eq!(a.accounts, [both.accounts[i]]);
        for wrong in [first - 1, first + 1, 111] {
            assert_eq!(release.plan(&inst, wrong, &markets).err().unwrap(), "not a share of the polytope escrow");
        }
        release.pays = Pays::Last { first: side };
        let b = release.plan(&inst, 111 - first, &markets).unwrap();
        assert_eq!(b.accounts, [both.accounts[1 - i]]);
        assert_eq!(a.after, b.before.0);
        assert_eq!(b.after, both.after);
        assert_ne!(a.tx(), b.tx());
        assert_eq!(a.accounts[0].1 + b.accounts[0].1, 111);
    }
}

#[test]
fn external_finality_tip_is_capped_then_stops_at_the_reserve_floor() {
    use crate::chains::{Anchor, SolanaConfig};
    use panzk_zkvm::solana_squared::canonical_markets::fixtures::Solana;
    use panzk_zkvm::solana_squared::market_rule::Feed;

    // Real slot-table openings for a three-checkpoint synthetic chain.
    let genesis = [0x53; 32];
    let account = [0x77; 32];
    let first = 482_000_000;
    let feed = Feed::Solana { chain: genesis, address: account, offset: 0 };
    let mut chain = Solana::new(0x5a);
    for k in 0..3 {
        chain.slot(first + k, &[(account, vec![k as u8 + 1; 48])]);
    }
    let anchors: Vec<_> = chain.followed().iter().map(|a| a.to_bytes()).collect();
    let mut n = Net::with(|c| c.chains.solana.push(SolanaConfig::of(&genesis, &chain.followed())));
    let u = User(n.sequencer.house.clone().unwrap());
    let mut l = venue(n.e()).unwrap();
    l.key.feeds[0].feed = feed.clone();
    l.key.feeds[0].from_block = first - 2;
    l.key.epoch_cap = 7;
    l.key.reserve_floor = 100;
    l.before = l.key.genesis(l.before.gauge.kernel.slbc.clone(), l.before.gauge.kernel.slrn.clone()).unwrap();
    let home = short(&l.key.home());
    l.action = Move::Endow { amount: 111 };
    n.act(vec![signed_act(&n, &u, &l, [77; 4], None).unwrap()]);
    let mut remaining = 111;
    for (i, pay) in [7u64, 4, 0].into_iter().enumerate() {
        let block = first + i as u64;
        l = (*n.m().venues[&home]).clone();
        let shown = chain.shows(&feed, block, block).unwrap();
        l.action = Move::ClaimRelayerBounty { feed: 0, block, shown: Box::new(shown) };
        let salt = [99, block, 3, 4];
        assert!(signed_act(&n, &u, &l, salt, None).is_err());
        n.act(vec![MarketAct::Claims { of: Act::Follow { of: Anchor::Solana {
            genesis_hex: hex::encode(genesis), anchor_hex: hex::encode(&anchors[i]),
        } } }]);
        let q = ask(&n, json!({"venue":"autopoietic_venue", "address":hex::encode(address_of(&home)),
            "tip":{"feed":0, "block":block}})).unwrap();
        assert_eq!(q["relayer"]["amount"], pay.to_string());
        let old = n.has(&u.at(0), l.key.reward)[1];
        n.act(vec![signed_act(&n, &u, &l, salt, None).unwrap()]);
        let g = &n.m().venues[&home].before.gauge;
        remaining -= pay;
        assert_eq!((g.spent, g.endowment, g.heads[0].block), (pay, remaining, block));
        assert_eq!(n.has(&u.at(0), l.key.reward)[1] - old, i128::from(pay));
        assert_eq!(n.has(&home, l.key.reward)[1], i128::from(remaining));
        l.before = n.m().venues[&home].before.clone();
        assert!(signed_act(&n, &u, &l, salt, None).unwrap_err().contains("no newer"));
    }
}

#[test]
fn circuit_prize_on_this_ledger_binds_salt_and_finder_account() {
    use crate::wire::MempoolAction;
    use panzk_zkvm::solana_squared::bounty_hunter::supercompile_slbc_slrn;
    let mut n = Net::new();
    let u = User(n.sequencer.house.clone().unwrap());
    let vk = vk_of(&VkDesc::Signer(u.pk()));
    let to = home_of(&vk, None, &[0; 4], 0);
    n.batch(&[(address_of(&to), 10_000)], vec![MempoolAction::CreateAccount {
        vk, commitment: [0; 4], number: 0, signer_pubkey_hex: Some(u.hex()),
    }]);
    let mut l = venue(n.e()).unwrap();
    let home = short(&l.key.home());
    for action in [
        Move::LockShieldedLp { shares: 64, open_at: Some(1) },
        Move::TradeWithFeeSplit { route: Route::Ladder { delta_lots: 2 } },
    ] {
        l.action = action;
        n.act(vec![signed_act(&n, &u, &l, [24, 25, n.slot(), 10], None).unwrap()]);
        l = (*n.m().venues[&home]).clone();
    }
    let k = &l.before.gauge.kernel;
    let up = supercompile_slbc_slrn(&k.slbc, &k.slrn, &l.key.kernel.weights).unwrap().unwrap();
    let salt = [24, 25, 26, 27];
    let request = |dest, s| {
        let action = Move::ClaimSupercompileUpgrade {
            slbc: up.slbc.clone(), slrn: up.slrn.clone(),
            certificate: up.certificate(&k.slbc, &k.slrn, &u.pk()), finder: u.pk(),
            salt, payout: KernelPayout::Here(dest),
        };
        signed_act(&n, &u, &AutopoieticLeg { action, ..l.clone() }, s, None)
    };
    assert!(request(u.at(0), salt).unwrap_err().contains("another improvement payee"));
    assert!(request(to, [0; 4]).unwrap_err().contains("another improvement salt"));
    let act = request(to, salt).unwrap();
    assert_eq!(touches(&n.member, &act), vec![to]);
    let was = n.has(&to, NATIVE)[0];
    n.act(vec![act]);
    let paid = k.bounty - n.m().venues[&home].before.gauge.kernel.bounty;
    assert!(paid > 0);
    assert_eq!(n.has(&to, NATIVE)[0], was + i128::from(paid) - 5000);
}
