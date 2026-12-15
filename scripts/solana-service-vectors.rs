// Standalone differential against the same sources linked into the SDK and SBF.
extern crate self as dsig_solana_wire;
#[path = "../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs"]
mod market;
#[path = "../dsig-v2/crates/dsig-solana-wire/src/row_service.rs"]
pub mod row_service;

use market::{Offer, Request};
use std::io::{self, BufRead};

fn main() {
    let mut counts = [0usize; 6];
    let mut risk = market::RiskAccount::new(0);
    let (mut issues, mut resolved, mut queues) = (0, 0, 0);
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let tag = fields.next().unwrap();
        let ns = fields
            .map(|s| s.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        let kind = match (tag, ns.as_slice()) {
            ("queue", &[cap, n, rotate, ref result @ ..]) => {
                let mut q = market::ReadyQueue::new(cap as usize);
                for i in 0..n {
                    assert!(q.admit(i));
                }
                assert!(!q.admit(0));
                q.advance(rotate == 1);
                q.admit(n);
                q.admit(n + 1);
                for i in result {
                    assert_eq!(q.head(), Some(i));
                    q.advance(false);
                }
                assert_eq!(q.head(), None);
                assert_eq!(q.horizon(50, 1, 3), Some(50 * (cap + 3)));
                assert_eq!(q.horizon(u64::MAX, 1, 3), None);
                queues += 1;
                continue;
            }
            ("reset", &[r]) => {
                risk = market::RiskAccount::new(r);
                continue;
            }
            ("issue", &[i, fee, on_success, on_failure, margin, advance, need, ok, committed]) => {
                let terms = market::Attempt {
                    fee,
                    on_success,
                    on_failure,
                    margin,
                };
                assert_eq!(risk.required(terms), Some(u128::from(need)));
                assert_eq!(risk.issue(i, terms, advance), ok == 1);
                assert_eq!(risk.committed(), u128::from(committed));
                assert!(!risk.issue(i, terms, advance));
                issues += 1;
                continue;
            }
            ("finish", &[i, success, committed]) => {
                assert!(!risk.finish(i + 1, success == 1));
                assert!(risk.finish(i, success == 1));
                assert!(!risk.finish(i, success == 1));
                assert_eq!(risk.committed(), u128::from(committed));
                resolved += 1;
                continue;
            }
            ("audit", &[n]) if n > 0 => {
                println!("{n} Lean theorem declarations audited, including generated lemmas.");
                continue;
            }
            ("bond", &[b, k]) => {
                assert_eq!(
                    (b, k),
                    (row_service::WRITER_BOND, row_service::SWEEP_REWARD)
                );
                0
            }
            ("advance", &[idle, rent, gift, floor, ok, value]) => {
                assert_eq!(
                    row_service::advance(idle, rent, gift, floor),
                    (ok == 1).then_some(value),
                    "{line}"
                );
                1
            }
            ("split", &[t, a, b, ref tail @ ..]) => {
                let expected: Option<[u64; 3]> =
                    (!tail.is_empty()).then(|| tail.try_into().unwrap());
                assert_eq!(
                    row_service::fee_shares(t, a.try_into().unwrap(), b.try_into().unwrap()),
                    expected,
                    "{line}"
                );
                2
            }
            (
                "book",
                &[budget, now, min_slots, rent, setup, per_slot, upload, finish, lost, sweep, w, r, e, winner, ref offers @ ..],
            ) => {
                let request = Request {
                    budget,
                    now,
                    min_slots,
                    rent,
                    setup,
                    per_slot,
                    upload,
                    finish,
                    lost,
                    sweep,
                    wins: w.try_into().unwrap(),
                    races: r.try_into().unwrap(),
                    expiries: e.try_into().unwrap(),
                };
                let (chunks, extra) = offers.as_chunks::<7>();
                assert!(extra.is_empty());
                let book: Vec<_> = chunks
                    .iter()
                    .map(
                        |&[total, a, b, deadline, reserve, writer_float, closer_float]| Offer {
                            total,
                            capital_bps: a.try_into().unwrap(),
                            upload_bps: b.try_into().unwrap(),
                            deadline,
                            reserve,
                            writer_float,
                            closer_float,
                        },
                    )
                    .collect();
                assert_eq!(
                    request.choose(&book).map_or(0, |i| i as u64 + 1),
                    winner,
                    "{line}"
                );
                3
            }
            ("minimum", &[a, b, x, y, z, ref tail @ ..]) if tail.len() <= 1 => {
                assert_eq!(
                    market::minimum_robust(a.try_into().unwrap(), b.try_into().unwrap(), [x, y, z]),
                    tail.first().copied(),
                    "{line}"
                );
                4
            }
            ("exit", &[a,b,x,y,z,g,f,ref tail @ ..]) => {
                let range = market::exit_range(a as u16, b as u16, [x,y,z], g, f);
                let values = range.map(|r| vec![*r.start(),*r.end()]).unwrap_or_default();
                assert_eq!(values, tail, "{line}");
                5
            }
            _ => panic!("unrecognized vector {line}"),
        };
        counts[kind] += 1;
    }
    assert_eq!((issues, queues), (320, 90));
    assert!(resolved > 0);
    println!("Checked {issues} risk decisions, {resolved} resolutions plus replay controls, {queues} queue transitions.");
    assert_eq!(counts, [1, 750, 1053, 468, 88, 528]);
    println!(
        "Lean and Rust agree on bond terms, {} rent advances, {} fee splits, {} offer books, {} robust minima and {} exit ranges.",
        counts[1], counts[2], counts[3], counts[4], counts[5]
    );
}
