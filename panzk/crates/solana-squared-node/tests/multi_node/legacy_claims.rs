// SPDX-License-Identifier: AGPL-3.0-or-later
//! Phase II compatibility tests. Guest programs, PrivateStep, treasury
//! admission and secondary market writes still need the old vault.
//! The ordinary network and the seeder run on the proof vault.

use super::*;

pub(super) const EXECUTION: L1ExecutionKind = L1ExecutionKind::CommitteeFastPath;

#[test]
fn private_child_and_treasury_upgrade() {
    let n = Net::up(EXECUTION);
    let events = Events::of(&n.sequencer);
    let alice = user(60);
    n.open_account(&alice);
    n.deposit(&address_of(&account_of(&alice)), 10_000_000);
    timed("a private child", || a_private_child_settles(&n, &alice));
    let (treasury, candidates) = timed("a treasury", || a_treasury_upgrades_itself(&n));
    timed("a corrupt operator", || members_sign_only_what_they_locked(&n, &events, &treasury, &candidates));
}

/// Keep the live gauge, portfolio and basket writes under test until the
/// proof room admits all three. They are absent from ordinary proof genesis.
#[test]
fn gauge_portfolio_and_basket_writes() {
    use solana_squared_node::demo_seed::{SeedDemoArgs, seed_demo};
    let n = Net::up(EXECUTION);
    let mut args = SeedDemoArgs::for_localnet(&n.of.dir);
    args.no_agent = true;
    args.seed_flow_maker = false;
    let report = seed_demo(&args).unwrap().markets;
    check_secondary_markets(&n, &args, &report);
}
