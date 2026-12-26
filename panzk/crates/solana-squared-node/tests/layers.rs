// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network with a child, as a visitor of its page has it: an account goes from Solana into the network and from there into the child, and comes home with and without whoever collects the
//! child's messages; and an order from another chain has one record.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use serde_json::{Value, json};
use solana_squared_node::cli::{LocalnetHandle, LocalnetOptions, localnet_up};

#[path = "multi_node/ports.rs"]
mod ports;

struct Net(LocalnetHandle);

#[test]
fn concurrent_localnets_reserve_disjoint_ports() {
    let (a, b) = (ports::free_ports(), ports::free_ports());
    assert!(a.abs_diff(b) >= 96);
    for base in [a, b] {
        assert!(std::net::TcpListener::bind(("127.0.0.1", base + 95)).is_err());
    }
}

impl Drop for Net {
    fn drop(&mut self) {
        if std::thread::panicking() {
            for p in &self.0.processes {
                let log = std::fs::read_to_string(self.0.dir.join("logs").join(format!("{}.log", p.name))).unwrap_or_default();
                let lines: Vec<&str> = log.lines().collect();
                eprintln!("--- {}\n{}", p.name, lines[lines.len().saturating_sub(8)..].join("\n"));
            }
        }
        let _ = self.0.down();
    }
}

impl Net {
    fn ask(&self, post: bool, path: &str, body: Value) -> Result<Value, String> {
        let url = format!("{}{path}", self.0.manifest.light_client_url);
        let r = ureq::request(if post { "POST" } else { "GET" }, &url).timeout(Duration::from_secs(120));
        let sent = if post { r.send_string(&body.to_string()) } else { r.call() };
        let v: Value = match sent {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().unwrap(),
            Err(e) => panic!("{path}: {e}"),
        };
        if v["ok"].is_null() { Err(v["error"].as_str().unwrap_or("nothing").into()) } else { Ok(v["ok"].clone()) }
    }

    fn step(&self, id: &str, what: &str, body: Value) -> Value {
        let t = Instant::now();
        let v = self.ask(true, &format!("/layers/trips/{id}/{what}"), body).unwrap_or_else(|e| panic!("{what}: {e}"));
        println!("{what}: {:.2?} {}", t.elapsed(), v["log"].as_array().unwrap().last().unwrap());
        v
    }
}

fn up() -> (tempfile::TempDir, Net) {
    let base_port = ports::free_ports();
    let dir = tempfile::tempdir().unwrap();
    let counter = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
    let o = LocalnetOptions { base_port, layers: Some(counter), binary: Some(PathBuf::from(env!("CARGO_BIN_EXE_solana-squared"))), ..LocalnetOptions::new(dir.path().join("net")) };
    let t = Instant::now();
    let net = Net(localnet_up(&o).unwrap());
    println!("up in {:.2?}", t.elapsed());
    (dir, net)
}

#[test]
fn an_account_goes_down_and_comes_home_with_and_without_the_collector() {
    let (_dir, n) = up();
    assert_eq!(n.ask(false, "/network", json!(null)).unwrap()["layers"], true);
    let trip = n.ask(true, "/layers/trips", json!({})).unwrap();
    let id = trip["id"].as_str().unwrap().to_owned();
    assert_eq!((&trip["here"]["count"], &trip["shell"], &trip["below"], &trip["solana"]["bridge"]), (&json!("3"), &Value::Null, &Value::Null, &json!(true)));
    let number = trip["here"]["number"].clone();

    // Down: a shell with its number is left, and it is counted there and nowhere else.
    let v = n.step(&id, "down", json!({}));
    assert_eq!((&v["here"], &v["shell"]["number"], &v["below"]["count"], &v["below"]["number"]), (&Value::Null, &number, &json!("3"), &number));
    let v = n.step(&id, "touch", json!({}));
    assert!(v["log"].as_array().unwrap().last().unwrap()["refused"].is_string(), "its shell is not counted");
    let v = n.step(&id, "count", json!({ "by": 4 }));
    assert_eq!((&v["below"]["told"], &v["below"]["count"], &v["waiting"]), (&json!("7"), &json!("3"), &json!(1)), "run at once, and settled later");
    let v = n.step(&id, "home", json!({}));
    assert_eq!((&v["here"]["count"], &v["here"]["number"], &v["shell"], &v["below"]), (&json!("7"), &number, &Value::Null, &Value::Null));

    // Down again. The collector runs one more and is gone before it settles: home without it, as the last settled batch has it.
    n.step(&id, "down", json!({}));
    n.step(&id, "count", json!({ "by": 5 }));
    let v = n.step(&id, "vanish", json!({}));
    assert_eq!(v["log"].as_array().unwrap().last().unwrap()["lost"], 1);
    assert!(n.ask(true, &format!("/layers/trips/{id}/count"), json!({})).is_err());
    let v = n.step(&id, "home", json!({}));
    assert_eq!((&v["here"]["count"], &v["shell"]), (&json!("7"), &Value::Null));
    let v = n.step(&id, "touch", json!({}));
    assert_eq!(v["here"]["count"], "8", "it is the network's again");

    // Two orders: one filled, and one that nobody filled in time. Each has one record.
    let fill = n.ask(true, "/layers/orders", json!({ "lamports": 40_000_000, "seconds": 600 })).unwrap();
    let at = format!("/layers/orders/{}", fill["id"].as_str().unwrap());
    assert!(fill["record"].is_null() && fill["settle_call"].is_null());
    let v = n.ask(true, &format!("{at}/expire"), json!({})).unwrap();
    assert!(v["record"].is_null() && v["log"][0]["refused"].is_string(), "not before its time");
    let v = n.ask(true, &format!("{at}/fill"), json!({})).unwrap();
    assert_eq!((&v["record"]["kind"], &v["record"]["payee"]), (&json!("filled"), &fill["payee"]));
    let v = n.ask(true, &format!("{at}/fill"), json!({})).unwrap();
    assert!(v["log"][2]["refused"].is_string(), "once");
    let t = Instant::now();
    while n.ask(false, &at, json!(null)).unwrap()["arrived"] != "40000000" {
        assert!(t.elapsed() < Duration::from_secs(60), "the deposit is in the ledger");
        std::thread::sleep(Duration::from_millis(200));
    }
    // The process has it back for the next visitor, and still says what arrived.
    let account = format!("/light/account/{}", fill["to"].as_str().unwrap());
    let left = |v: Result<Value, String>| v.ok().and_then(|v| v["lamports"].as_str().map(|l| l != "0")).unwrap_or(false);
    while left(n.ask(false, &account, json!(null))) {
        assert!(t.elapsed() < Duration::from_secs(180), "the lamports are taken back");
        std::thread::sleep(Duration::from_millis(500));
    }
    let filled = n.ask(false, &at, json!(null)).unwrap();
    assert_eq!(filled["arrived"], "40000000");
    assert!(n.ask(true, "/layers/orders", json!({ "lamports": 1_000_000_000 })).is_err(), "more than one visitor may take at once");
    let late = n.ask(true, "/layers/orders", json!({ "seconds": 3 })).unwrap();
    let at = format!("/layers/orders/{}", late["id"].as_str().unwrap());
    std::thread::sleep(Duration::from_secs(5));
    let v = n.ask(true, &format!("{at}/fill"), json!({})).unwrap();
    assert!(v["record"].is_null(), "not after its time");
    let v = n.ask(true, &format!("{at}/expire"), json!({})).unwrap();
    assert_eq!((&v["record"]["kind"], v["settle_call"].as_str().map(str::len)), (&json!("expired"), Some(2 * 610)));
    // Those are calls that the escrow takes: its bytes, run by the Lean project's `evm-order-escrow`.
    let Some(run) = std::env::var_os("EVM_ORDER_ESCROW") else { return eprintln!("EVM_ORDER_ESCROW names no evm-order-escrow, so the escrow was not run on these calls") };
    let dir = tempfile::tempdir().unwrap();
    for (name, v) in [("filled", &filled), ("expired", &v)] {
        for call in ["fund", "settle"] {
            std::fs::write(dir.path().join(format!("{name}.{call}")), hex::decode(v[format!("{call}_call")].as_str().unwrap()).unwrap()).unwrap();
        }
    }
    assert!(std::process::Command::new(run).arg(dir.path()).status().unwrap().success(), "the escrow takes what the page shows");
}
