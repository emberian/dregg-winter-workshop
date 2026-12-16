use super::*;
use std::io::Write;
use std::process::{Command, Stdio};

fn usage(id: u8, max: u64, price: u64, paid: u64) -> LeaseUsage {
    LeaseUsage {
        terms: Terms::open_from_seed(&[id; 32], max, price, 500, [id; 32], [42; 32]).unwrap(),
        paid,
    }
}

#[test]
fn variable_rust_bills_reach_the_actual_javascript_consumer() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let script = r#"
import assert from "node:assert/strict";
import fs from "node:fs";
import {pathToFileURL} from "node:url";
await import(pathToFileURL(process.argv[1]).href);
const {parseReceipt,validateServiceBill:check}=globalThis.DreggServiceBill;
const bills=fs.readFileSync(0,"utf8").trim().split("\n").map(parseReceipt);
assert.deepEqual(bills.map(x=>x.workers.length),[3,1,0]);
const expected={budget:40,tier:"Everyday80",model:"synthetic",fees:3,
 workers:[{lease:1,unit_price:3,reserved:15,paid:9},
          {lease:2,unit_price:2,reserved:8,paid:0},
          {lease:3,unit_price:7,reserved:14,paid:7}]};
check(bills[0],expected);
assert.equal(bills[0].buyer.remaining,74);
assert.equal(bills[0].verified_steps,4);
check(bills[1],{budget:5,tier:"Everyday80",model:"synthetic",fees:0});
check(bills[2],{budget:0,tier:"Everyday80",model:"synthetic",fees:0});
const bad=structuredClone(bills[0]);
bad.workers[0].paid=3;bad.workers[0].ticks=1;bad.workers[0].refunded=12;
bad.workers[1].paid=6;bad.workers[1].ticks=3;bad.workers[1].refunded=2;
bad.verified_steps=5;
// A balanced reassignment is arithmetically valid but violates the observed bill.
check(bad);
assert.throws(()=>check(bad,expected));
assert.throws(()=>check(bills[0],{...expected,budget:39}));
assert.throws(()=>check(bills[0],{...expected,fees:2}));
assert.throws(()=>check(bills[0],{...expected,workers:expected.workers.slice(1)}));
"#;
    let mut child = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(script)
        .arg(root.join("dreggference/web/src/service-receipt.js"))
        .stdin(Stdio::piped())
        .spawn()
        .expect("Node must be available for consumer parity");
    let mut pipe = child.stdin.take().unwrap();
    let mut jsonl = String::new();
    for accounting in [
        Accounting::reconcile(
            93,
            3,
            74,
            4,
            &[usage(1, 5, 3, 9), usage(2, 4, 2, 0), usage(3, 2, 7, 7)],
        )
        .unwrap(),
        Accounting::reconcile(5, 0, 5, 0, &[usage(4, 1, 5, 0)]).unwrap(),
        Accounting::reconcile(0, 0, 0, 0, &[]).unwrap(),
    ] {
        let json = Bill {
            purchase_id: [9; 32],
            tier: "Everyday80",
            model: "synthetic",
            accounting,
            seller: 17,
        }
        .json();
        // Serializer has no whitespace inside literals, so compact line framing
        // preserves its bytes while allowing multiple independently produced cases.
        let row = json.lines().map(str::trim).collect::<String>();
        writeln!(pipe, "{row}").unwrap();
        jsonl.push_str(&row);
        jsonl.push(char::from(10));
    }
    drop(pipe);
    assert!(
        child.wait().unwrap().success(),
        "actual JS consumer disagreed with Rust bill"
    );
    let mut viewer = Command::new("node")
        .arg(root.join("dreggference/web/scripts/market-bill-check.mjs"))
        .arg("--jsonl")
        .stdin(Stdio::piped())
        .spawn()
        .expect("Node must be available for actual viewer composition");
    viewer
        .stdin
        .take()
        .unwrap()
        .write_all(jsonl.as_bytes())
        .unwrap();
    assert!(
        viewer.wait().unwrap().success(),
        "viewer rejected Rust-produced variable bills"
    );
}

#[test]
fn malformed_usage_is_refused_before_serialization() {
    use dreggference_sdk::service_bill::BillError;
    let a = usage(1, 5, 3, 9);
    assert_eq!(
        Accounting::reconcile(93, 3, 74, 4, &[a, a]),
        Err(BillError::DuplicateLease)
    );
    assert_eq!(
        Accounting::reconcile(93, 3, 74, 4, &[usage(1, 5, 3, 10)]),
        Err(BillError::NonIntegralPayment)
    );
    assert_eq!(
        Accounting::reconcile(93, 3, 74, 4, &[usage(1, 5, 3, 18)]),
        Err(BillError::OverpaidLease)
    );
    assert_eq!(
        Accounting::reconcile(4, 0, 4, 0, &[usage(1, 1, 5, 0)]),
        Err(BillError::Underfunded)
    );
    assert_eq!(
        Accounting::reconcile(93, 3, 74, 5, &[a]),
        Err(BillError::UsageMismatch)
    );
    assert_eq!(
        Accounting::reconcile(93, 3, 74, 3, &[a]),
        Err(BillError::BalanceMismatch)
    );
}

#[test]
fn canonical_json_refuses_unrepresentable_accounting() {
    let bill = Accounting::reconcile(
        93,
        3,
        74,
        4,
        &[usage(1, 5, 3, 9), usage(2, 4, 2, 0), usage(3, 2, 7, 7)],
    )
    .unwrap();
    assert!(bill.json_accounting().is_ok());
    let large = Accounting::reconcile(u64::MAX, 0, u64::MAX, 0, &[]).unwrap();
    assert!(large.json_accounting().is_err());
}
