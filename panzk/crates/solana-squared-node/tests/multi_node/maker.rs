// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared seed-demo --keep` beside a network: a visitor who buys is met by its order, after one who sells it buys, it stands again after each, and it places nothing twice.

use std::process::{Child, Command, Stdio};

use super::*;

/// The command, killed when this is dropped.
struct Keeper {
    process: Child,
    log: std::path::PathBuf,
}

impl Drop for Keeper {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
        if std::thread::panicking() {
            eprintln!("--- the maker\n{}", self.said());
        }
    }
}

impl Keeper {
    fn of(n: &Net, log: &str, most_orders: u64, most_lamports: u64) -> Keeper {
        let log = n.of.dir.join("logs").join(log);
        let to = std::fs::File::create(&log).unwrap();
        let process = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["seed-demo", "--keep", "--dir", n.of.dir.to_str().unwrap(), "--payer-key", &n.file("keys/payer.key"), "--maker-lamports", "100000000"])
            .args(["--most-lamports-a-day", &most_lamports.to_string(), "--most-orders-a-day", &most_orders.to_string()])
            .stdout(to.try_clone().unwrap())
            .stderr(Stdio::from(to))
            .spawn()
            .unwrap();
        Keeper { process, log }
    }

    fn said(&self) -> String {
        std::fs::read_to_string(&self.log).unwrap_or_default()
    }

    fn says(&self, what: &str) {
        until(&format!("the maker to say {what:?}"), || self.said().contains(what).then_some(()));
    }
}

fn kept(n: &Net) -> Value {
    std::fs::read(n.of.dir.join("demo-maker.json")).ok().and_then(|b| serde_json::from_slice(&b).ok()).unwrap_or_default()
}

/// A light client that has a new header and not yet the state after it says to ask again.
fn state(n: &Net) -> Value {
    until("the state", || ask("GET", &format!("{}/state", n.gateway), None).ok())
}

/// Wait until an order of the maker's on `side` that is not `last` rests, and say which.
fn stands(n: &Net, side: &str, last: &str) -> String {
    until(&format!("the maker to stand ({side})"), || {
        let o = kept(n)["order"].clone();
        let intent = o["intent"].as_str()?.to_owned();
        let rests = state(n)["window"].as_array().unwrap().iter().any(|w| w["intent"] == intent.as_str());
        (rests && o["side"] == side && intent != last).then_some(intent)
    })
}

/// One order of `w` on `side`, with the notes that it has: what the network says of it.
fn offers(n: &Net, network: &Value, w: &Notes, side: FlowSide, payees: [u8; 2]) -> Value {
    let (asset, give, tick) = if side == FlowSide::Buy { (NATIVE, 200_000_000, 80) } else { (PoolEnv::of(n.m()).unwrap().unwrap().amm.asset, 100_000_000, 50) };
    let s = state(n);
    let (mine, tree) = w.find(&s);
    let note = mine.into_iter().filter(|m| m.1.note.asset_id == amm::note_asset(asset)).max_by_key(|m| m.1.note.amount).expect("a note of the faucet's");
    let (body, ..) = order(n, network, w, &s, &note, &tree, side, give, tick, payees);
    n.post("/swap", &body).unwrap()
}

/// Somebody new, with what the network's faucet gives.
fn visitor(n: &Net, i: u8) -> Notes {
    let sk = [i; 32];
    let w = Notes { sk, wallet: Wallet::from_seed(&[i ^ 0x55; 32], &pool5_pk_prf(&sk)) };
    n.post("/faucet", &json!({ "address": hex::encode(w.payee(1).0) })).unwrap();
    w
}

/// Its purchases here are paid with what it had of the faucet and of its sales: it may take nothing of the payer's.
#[test]
fn the_maker_stands_again() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    assert_eq!(n.status()["settled_by"], "proof");
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    let visitor = |i: u8| visitor(&n, i);
    let keeper = Keeper::of(&n, "maker-1.log", 200, 0);
    let first = stands(&n, "sell_tusd", "");

    // One who buys is met by it, and it stands again.
    let said = offers(&n, &network, &visitor(0x31), FlowSide::Buy, [2, 3]);
    let immediate = PoolEnv::of(n.m()).unwrap().unwrap().shielded.on_l1();
    let paid = if immediate { said["money"].is_string() } else { said["pendingSelfSettle"] == true };
    assert!(paid || said["waits"] == true, "{said}");
    let second = stands(&n, "sell_tusd", &first);
    assert_eq!(num(&state(&n)["cleared"]["filled"]), 2);

    // Killed and started again it knows its order. What it did is as it was, and it sent nothing.
    // A turn writes "waited" before it collects the previous payout. Snapshot after both writes.
    let did = until("the maker to collect and record its resting order", || {
        Some(kept(&n)).filter(|k| k["order"]["waited"] == true && k["owed"] == json!([]))
    });
    drop(keeper);
    let keeper = Keeper::of(&n, "maker-2.log", 200, 0);
    keeper.says("its order rests (sell_tusd), 1 in the window");
    assert_eq!((kept(&n), text(&did["order"]["intent"])), (did.clone(), &*second));
    let two = Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(["seed-demo", "--keep", "--dir", n.of.dir.to_str().unwrap(), "--payer-key", &n.file("keys/payer.key")]).output().unwrap();
    assert!(!two.status.success() && String::from_utf8_lossy(&two.stderr).contains("another process keeps the maker"), "{two:?}");

    // One who sells meets nobody. The maker then buys, and the next who sells is met.
    offers(&n, &network, &visitor(0x32), FlowSide::Sell, [2, 3]);
    let third = stands(&n, "buy_tusd", &second);
    let cleared = num(&state(&n)["cleared"]["seq"]);
    offers(&n, &network, &visitor(0x34), FlowSide::Sell, [2, 3]);
    stands(&n, "sell_tusd", &third);
    assert!(num(&state(&n)["cleared"]["seq"]) > cleared);
    // It collected what each of its orders was paid, with those that got nothing: none of them waits any more.
    let mine = [&first, &second, &third];
    until("the maker to collect", || (kept(&n)["owed"].as_array().unwrap().is_empty()).then_some(()));
    let waits: Vec<String> = state(&n)["pendingFlowSettles"].as_array().unwrap().iter().map(|x| text(&x["escrowCm"]).to_owned()).collect();
    assert_eq!(waits.is_empty(), immediate, "{waits:?}");
    assert!(mine.iter().all(|m| !waits.contains(m)), "{waits:?}");
    // One that has no more orders for today says so, and places none.
    drop(keeper);
    let keeper = Keeper::of(&n, "maker-3.log", 1, 0);
    keeper.says("its order rests (sell_tusd)");
    let last = kept(&n)["order"]["intent"].clone();
    offers(&n, &network, &visitor(0x33), FlowSide::Buy, [2, 3]);
    keeper.says("BOUND REACHED");
    n.still();
    assert!(state(&n)["window"].as_array().unwrap().is_empty() && kept(&n)["order"]["intent"] == last);
}

/// A faucet that gives no SOL, and one who sells comes first. A purchase then takes SOL of the payer's: while the day has too little of it the maker says so and sells, and with enough it deposits once and buys.
#[test]
fn a_purchase_takes_no_more_than_the_day_has() {
    let n = Net::with(|o| {
        o.execution = L1ExecutionKind::in_room(step::closed::mosaic::ROOM);
        o.faucet_lamports = 0;
    });
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    let keeper = Keeper::of(&n, "maker-1.log", 200, 99_000_000);
    let first = stands(&n, "sell_tusd", "");
    offers(&n, &network, &visitor(&n, 0x41), FlowSide::Sell, [2, 3]);
    keeper.says("BOUND REACHED: a purchase needs more SOL than --most-lamports-a-day leaves");
    let second = stands(&n, "sell_tusd", &first);
    assert_eq!(num(&kept(&n)["lamports"]), 0);
    drop(keeper);

    let keeper = Keeper::of(&n, "maker-2.log", 200, 150_000_000);
    keeper.says("its order rests (sell_tusd)");
    offers(&n, &network, &visitor(&n, 0x42), FlowSide::Sell, [2, 3]);
    let third = stands(&n, "buy_tusd", &second);
    let took = num(&kept(&n)["lamports"]);
    assert!((100_000_000..=150_000_000).contains(&took), "{took}");
    // Both previous sums had only sellers. With immediate payouts no clearing was written.
    assert_eq!(state(&n)["cleared"], Value::Null);
    offers(&n, &network, &visitor(&n, 0x43), FlowSide::Sell, [2, 3]);
    stands(&n, "sell_tusd", &third);
    let first_trade = &state(&n)["cleared"];
    assert_eq!(first_trade["filled"], 2);
    assert!(num(&first_trade["seq"]) > 0);
}

/// A network without a Flow key has no private orders. The maker says so and ends well, so that nothing starts it again.
#[test]
fn a_network_without_private_orders_has_no_maker() {
    let n = Net::with(|o| {
        o.execution = L1ExecutionKind::in_room(step::closed::mosaic::ROOM);
        o.pool = false;
    });
    let mut keeper = Keeper::of(&n, "maker.log", 200, 0);
    assert!(until("the maker to end", || keeper.process.try_wait().unwrap()).success(), "{}", keeper.said());
    assert!(keeper.said().contains("there is nothing to keep: network advertises flow=null"), "{}", keeper.said());
    assert_eq!(kept(&n), Value::Null);
}
