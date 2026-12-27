// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use super::tests::Net;
use crate::demo_seed::market_seed::{House, venue};
use panzk_zkvm::solana_squared::autopoietic_venue::AutopoieticMove;
use panzk_zkvm::solana_squared::market_evidence::show_ledger;

#[test]
fn funded_gauge_survives_replay_and_quotes_the_next_burn_and_relay() {
    let mut n = Net::new();
    let start = venue(n.e()).unwrap();
    let home = short(&start.key.home());
    let address = hex::encode(address_of(&home));
    let epoch = n.slot() / start.key.epoch_slots;
    let pk = n.e().house;
    let signer = n.sequencer.house.clone().unwrap();
    let house = |n: &Net| n.state.ledger.get(&holding(&pk, 0)).unwrap().as_vk().unwrap().clone();
    assert_eq!(view(&n.member, &n.state)["autopoieticVenues"], json!([]));
    for nonce in 0..3 {
        let h = House { inst: n.member.inst, signer: &signer, account: &house(&n), slot: n.slot() };
        let opening = n.m().venues.get(&home).map_or(&start, |l| &**l).clone();
        let act = h.liquidity(opening).unwrap().unwrap();
        n.act(vec![act]);
        assert_eq!(n.state.ledger.get(&home).unwrap().as_vk().unwrap().nonce, nonce + 1);
    }
    let lp = panzk_zkvm::solana_squared::step::OwingPort {
        home, kind: panzk_zkvm::solana_squared::autopoietic_venue::lp_kind(epoch), owner: holding(&pk, 0),
    };
    assert_eq!(lp.balance(&n.state.ledger).unwrap(), 64);
    let previous = n.state.ledger.clone();
    let h = House { inst: n.member.inst, signer: &signer, account: &house(&n), slot: n.slot() };
    let claims = ClaimsConfig::standard([400_000_000_000, 90_000_000_000]);
    let (escrow, act) = h.cover(n.e(), &claims).unwrap();
    assert!(h.cover(n.e(), &[]).is_err());
    assert!(h.liquidity((*n.m().venues[&home]).clone()).unwrap().is_none());
    n.act(vec![act]);
    // A venue and a partially paid cover have independent snapshot flags.
    // Check both together, including the old colliding proof tag.
    use panzk_zkvm::solana_squared::polytope_margin::{Settlement, settlement::{Pays, Release, Side}};
    let mut both = n.m().clone();
    let c = &mut both.polytope_covers[0];
    let release = Release { cover: c.cover.clone(), position: c.position.clone().unwrap(), pays: Pays::First(Side::Claim) };
    let mut writer = BinWriter::new();
    assert!(write_proof(&mut writer, &Proof::PolytopeSettle(Box::new(release.clone()))));
    let mut wire = writer.finish();
    assert_eq!(wire[4], 14);
    for tag in [14, 13] {
        wire[4] = tag;
        let Some(Proof::PolytopeSettle(decoded)) = read_proof(&mut BinReader::new(&wire)) else { panic!("release tag {tag}") };
        assert_eq!(*decoded, release);
    }
    c.half = Some((Settlement { liability_owed: 1, excess_collateral_refund: c.cover.posted - 1 }, Side::Claim));
    let mut writer = BinWriter::new();
    both.write(&mut writer);
    assert_eq!(Markets::read(n.e(), &mut BinReader::new(&writer.finish())).unwrap(), both);
    let before = n.state.to_bytes();
    let all = view(&n.member, &n.state);
    assert_eq!(all["autopoieticVenues"][0]["address"], address);
    assert_eq!(all["autopoieticVenues"][0]["totalShares"], "64");
    assert_eq!(all["autopoieticVenues"][0]["lockedDregg"], "0");
    assert_eq!(all["polytopeCovers"][0]["escrow"], hex::encode(address_of(&escrow.address())));
    assert_eq!(all["darkLadder"]["backed"], true);
    assert!(all["claims"].as_array().unwrap().iter().any(|c| c["dealer"]["nurbsDensity"].as_array().is_some_and(|a| !a.is_empty())));
    let ask = |epoch, shares, block| {
        let q: MarketQuote = serde_json::from_value(json!({ "venue": "autopoietic_venue", "address": address,
            "position": { "epoch": epoch, "shares": shares }, "tip": { "feed": 0, "block": block } })).unwrap();
        quote(&n.member, &n.state, &q)
    };
    let tip = previous.slot;
    // Exercise a real epoch boundary. The finalized advance can pay less
    // than the full-refresh quote, even with plenty of money in the pot.
    let out = ask(epoch, 32, tip).unwrap();
    assert_eq!(out["proverPerWeight"], "100");
    assert_ne!(out["keeperCap"], "0");
    let opening = &n.m().venues[&home];
    let here = n.member.inst;
    let seen = gauge::seen(n.m(), &n.state.ledger, here).unwrap();
    let step = |a| opening.before.step(&opening.key, n.slot(), &a, &here, &seen).unwrap();
    let burn = step(AutopoieticMove::BurnShieldedLp { epoch, shares: 32 });
    let reward = opening.before.vault.inc_pot + opening.before.gauge.endowment
        - burn.after.vault.inc_pot - burn.after.gauge.endowment;
    let fees = opening.before.vault.fee_pot - burn.after.vault.fee_pot;
    assert!(fees > 0 && reward > 0);
    assert_eq!(out["position"]["claimableFees"], dec(fees));
    assert_eq!(out["position"]["claimableReward"], dec(reward));
    let shown = show_ledger(&opening.key.feeds[0].feed, tip, &previous, &|x| n.m().clmm.sides(x)).unwrap();
    let relay = step(AutopoieticMove::ClaimRelayerBounty { feed: 0, block: tip, shown: Box::new(shown) });
    let paid = -net(&relay.moved, opening.key.reward);
    assert!(paid > 0);
    assert!(paid < out["feeds"][0]["fullRefresh"].as_str().unwrap().parse::<i128>().unwrap());
    assert_eq!(out["relayer"]["amount"], paid.to_string());
    assert_eq!(out["feeds"][0]["claimable"], paid.to_string());
    assert!(ask(epoch, 0, tip).is_err() && ask(epoch, 65, tip).is_err());
    assert!(ask(epoch + 1, 1, tip).is_err() && ask(epoch, 1, tip - 1).is_err() && ask(epoch, 1, tip + 1).is_err());
    assert_eq!(n.state.to_bytes(), before);
    let m = n.state.markets.as_mut().unwrap();
    std::sync::Arc::make_mut(m.venues.get_mut(&home).unwrap()).before.gauge.endowment += 1;
    assert!(m.holds(n.member.markets.as_ref().unwrap(), &n.state.ledger).is_err());
}
