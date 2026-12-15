// Apply the real wallet's cost and rotation rules to other workloads.
// This is a planning control. No assertion of a common wire, deployment,
// concurrent landing rate, rent coverage or sponsor authority.
extern crate self as dsig_solana_wire;
#[allow(dead_code)]
#[path = "../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs"]
mod market;
#[path = "../dsig-v2/crates/dsig-solana-wire/src/row_service.rs"]
pub mod row_service;
use market::{Attempt, ReadyQueue, RiskAccount};
use std::io::{self, BufRead};

fn main() {
    let mut a = std::env::args().skip(1);
    let mut param = |default: u64| {
        a.next()
            .map(|v| v.parse().expect("expected nonnegative integer"))
            .unwrap_or(default)
    };
    let lanes = param(4);
    let deadline = param(500);
    let loss = param(250_000);
    let per_packet = param(5000);
    let retries = param(0);
    let turn = param(1);
    let landing = param(2);
    assert!(a.next().is_none() && lanes>0 && deadline>0 && per_packet>0 && retries<=10000,
 "usage: solana-swarm-budget [queue-capacity deadline-slots risk-lamports fee-lamports extra-attempts turn-slots landing-slots]");
    let q = ReadyQueue::<usize>::new(lanes.try_into().unwrap());
    let delay = q.horizon(1, turn, landing).unwrap();
    assert!(delay > 0);
    let limit = ((deadline - 1) / delay).min(loss / per_packet);
    println!("Modeled {lanes} jobs, {turn} slot(s)/turn, {landing} landing, exclusive deadline {deadline}, risk {loss}, fee {per_packet}, extra attempts {retries}.");
    println!("Max {} successful packets under both limits. CU floor assumes unchanged work and full 1.4M packing. Fees only.",limit.saturating_sub(retries));
    println!(
        "{:<34} {:>4} {:>5} {:>6} {:>9} {:>8}  Evidence",
        "Scenario", "tx", "CUmin", "slots*", "lamports", "gate"
    );
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        let tx = fields[0].parse::<u64>().unwrap();
        let cu = fields[1].parse::<u64>().unwrap();
        let attempts = tx.checked_add(retries).unwrap();
        let slots = q
            .horizon(attempts, turn, landing)
            .unwrap()
            .checked_add(1)
            .unwrap();
        let cost = per_packet.checked_mul(attempts).unwrap();
        let mut risk = RiskAccount::new(loss);
        let mut paid = 0;
        let terms = Attempt {
            fee: per_packet,
            on_success: 0,
            on_failure: 0,
            margin: 0,
        };
        for i in 0..attempts {
            if !risk.issue(i, terms, 0) {
                break;
            }
            assert!(risk.finish(i, i >= retries));
            paid += 1;
        }
        assert_eq!(risk.committed(), u128::from(paid * per_packet));
        assert_eq!(paid == attempts, cost <= loss);
        let gate = match (slots <= deadline, paid == attempts) {
            (true, true) => "pass",
            (true, false) => "fee",
            (false, true) => "time",
            (false, false) => "both",
        };
        assert_eq!(gate == "pass", attempts <= limit);
        println!(
            "{:<34} {:>4} {:>5} {:>6} {:>9} {:>8}  {}",
            fields[2],
            tx,
            cu.div_ceil(1_400_000),
            slots,
            cost,
            gate,
            fields[3]
        );
        count += 1;
    }
    assert!(count > 0, "no Solana rows found");
    println!("* Minimum exclusive horizon for modeled worst case. Independent scenarios, including alternative paths and cumulative totals. Do not sum rows.");
}
