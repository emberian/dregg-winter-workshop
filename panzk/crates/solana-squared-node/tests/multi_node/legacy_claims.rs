// SPDX-License-Identifier: AGPL-3.0-or-later
//! Treasury upgrades and market writes on the proof network.

use super::*;

#[test]
fn treasury_upgrade_only_with_proved_contracts() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    let events = Events::of(&n.sequencer);
    let Some((treasury, candidates)) = timed("a treasury", || a_treasury_upgrades_itself(&n)) else { return };
    timed("a corrupt operator", || members_sign_only_what_they_locked(&n, &events, &treasury, &candidates));
}

/// Registering a gauge does not give the demo house any shares or
/// collateral. The wallet-funded path runs in the venues journey.
#[test]
fn gauge_portfolio_and_basket_writes_follow_proof_genesis() {
    use solana_squared_node::demo_seed::{SeedDemoArgs, seed_demo};
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    let mut args = SeedDemoArgs::for_localnet(&n.of.dir);
    args.no_agent = true;
    args.seed_flow_maker = false;
    let read = || ask("GET", &format!("{}/markets", n.gateway), None).unwrap();
    n.still();
    let before = read();
    let report = seed_demo(&args).unwrap().markets;
    let cfg = n.m().genesis_markets.as_ref().unwrap();
    if cfg.proof_shapes.is_some() && cfg.house_lamports == 0 {
        assert_eq!((report.scoring_dealers, report.autopoietic_venues, report.polytope_covers), (0, 1, 0));
        let markets = read();
        let gauges = before["autopoieticVenues"].as_array().unwrap();
        assert_eq!(gauges.len(), 1);
        assert_eq!(gauges[0]["proofMode"], "l1_proof");
        assert_eq!(gauges[0]["totalShares"], "0");
        assert_eq!(gauges[0]["lockedReward"], "0");
        assert_eq!(markets["autopoieticVenues"], before["autopoieticVenues"]);
        assert_eq!(before["polytopeCovers"], json!([]));
        assert_eq!(markets["polytopeCovers"], before["polytopeCovers"]);
        assert_eq!(markets["clmm"]["proofMode"], "l1_proof");
        return;
    }
    check_secondary_markets(&n, &args, &report);
}
