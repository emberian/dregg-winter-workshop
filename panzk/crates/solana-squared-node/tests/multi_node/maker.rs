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
fn offers_with(n: &Net, network: &Value, w: &Notes, side: FlowSide, payees: [u8; 2], crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd, until_offset: u64) -> Value {
    let (asset, give, tick) = if side == FlowSide::Buy { (NATIVE, 200_000_000, 80) } else { (PoolEnv::of(n.m()).unwrap().unwrap().amm.asset, 100_000_000, 50) };
    let s = state(n);
    let (mine, tree) = w.find(&s);
    let note = mine.into_iter().filter(|m| m.1.note.asset_id == amm::note_asset(asset)).max_by_key(|m| m.1.note.amount).expect("a note of the faucet's");
    let flow = &network["flow"];
    let ladder = FlowLadder { base: num(&flow["base"]), step: num(&flow["step"]), size: num(&flow["size"]) };
    let key = FlowEpochKey::from_bytes(&unhex(&flow["epochKey"])).unwrap();
    let (body, ..) = wallet_swap_with_crowd(n.m(), &key, &ladder, &w.wallet, &note, &tree, side, give, tick, payees, num(&s["slot"]) + until_offset, crowd);
    n.post("/swap", &body).unwrap()
}

fn offers(n: &Net, network: &Value, w: &Notes, side: FlowSide, payees: [u8; 2]) -> Value {
    offers_with(n, network, w, side, payees, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow, 40)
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
    assert!(state(&n)["window"].as_array().unwrap().iter().any(|w| w["intent"] == first.as_str() && w["crowd"] == "public_maker"), "standing maker must advertise public_maker");

    // A default private visitor does NOT clear against the standing maker alone (standing maker is not counted toward K=3);
    // once the same visitor explicitly replaces with owner-signed `trade_now`, it clears with the maker and the maker stands again.
    let v1 = visitor(0x31);
    let waits_priv = offers_with(&n, &network, &v1, FlowSide::Buy, [2, 3], panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private, 40);
    assert_eq!(waits_priv["waits"], true, "default private visitor must wait beside public standing maker: {waits_priv}");
    assert_eq!(state(&n)["window"].as_array().unwrap().len(), 2);
    let said = offers_with(&n, &network, &v1, FlowSide::Buy, [4, 5], panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow, 80);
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

/// On the lottery a big jump skips draws (Chain::draw only looks back two slots).
/// Give the producers another slot at a time until L1 has a stake certificate.
/// A quiet singleton can then wait 300 L1 slots for company (idle::deadline).
/// Age it once, relative to its own block, and let the proof and settlement run.
/// The on-demand network must wait for the maker itself after the half-lease jump.
fn quiet_tick(two_gear: bool, slot_len: u64, since_genesis: u64, pending: Option<u64>) -> u64 {
    if two_gear {
        return 0;
    }
    match pending {
        None => slot_len,
        Some(slot) => (slot * slot_len + 300).saturating_sub(since_genesis),
    }
}

#[test]
fn quiet_days_clock_stops_at_the_idle_deadline() {
    // Batch 10 in the failed run: the winning draw was 54,587. When the
    // wall-clock wait ended only 286 of its 300 L1 slots had elapsed.
    let at = 474_013_760 - 473_904_300;
    let won = Some(54_587);
    assert_eq!(quiet_tick(false, 2, at, None), 2);
    assert_eq!(quiet_tick(false, 2, at, won), 14);
    assert_eq!(quiet_tick(false, 2, at + 14, won), 0);
    assert_eq!(quiet_tick(false, 2, at + 15, won), 0);
    assert_eq!(quiet_tick(true, 1, 108_000, None), 0);
    assert_eq!(quiet_tick(true, 1, 108_000, Some(108_000)), 0);
}

/// Five producers and no visitor for `SSQ_QUIET_DAYS` days of Devnet's slots (one, where nobody says more). Where batches are made on demand the maker has one made in time, over and over; the lottery makes
/// its own. So the vault's lease never runs out, and then a visitor's private order is met. Without the maker the vault that waits for visitors can be frozen in the end, and is.
fn quiet_days(two_gear: bool, slot_len: u64) {
    let n = Net::with_lease(Some(216_000), |o| {
        o.execution = L1ExecutionKind::in_room("open");
        o.producers = vec![30, 25, 20, 15, 10];
        (o.two_gear, o.slot_len, o.seats, o.provers, o.max_seqs, o.wind_slots) = (two_gear, slot_len, 16, 1, 1_024, 216_000);
    }, |_| ());
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    let w = visitor(&n, 0x51);
    let keeper = Keeper::of(&n, "maker.log", 200, 0);
    let first = stands(&n, "sell_tusd", "");
    let days: u64 = std::env::var("SSQ_QUIET_DAYS").map_or(1, |d| d.parse().unwrap());
    let (began, mut times) = (n.see(), 0);
    while n.see().slot < began.slot + days * 360_000 {
        let before = n.see();
        // On the lottery no such gap comes of itself: half of a lease at once would look like one to the maker.
        let to = n.l1.warp_slots_rpc(before.lease_slots / if two_gear { 2 } else { 4 }).unwrap();
        let after = until("Solana to settle a batch after the clock jump", || {
            let s = n.see();
            // A settlement between the snapshot and the warp does not count.
            if s.seq > before.seq && s.last_settled_slot >= to {
                return Some(s);
            }
            let tip = s.certified.as_ref().and_then(|c| c.statement()).expect("the vault's stake statement");
            let pending = (tip.number > s.seq).then_some(tip.slot);
            let step = quiet_tick(two_gear, s.slot_len, s.slot - s.genesis, pending);
            if step > 0 {
                assert!(s.slot + step < s.last_settled_slot + s.lease_slots / 2, "lottery reached the maker's renewal threshold at batch {}", s.seq);
                if pending.is_some() {
                    println!("batch {} awaits settlement at L1 slot {}, advancing {step} slots for the idle deadline", s.seq, s.slot);
                }
                n.l1.warp_slots_rpc(step).unwrap();
            }
            None
        });
        assert!(!after.frozen && after.last_settled_slot <= before.last_settled_slot + after.lease_slots, "{} and {}", before.last_settled_slot, after.last_settled_slot);
        times += 1;
        println!("{} slots, {times} times, {} batches settled", after.slot - began.slot, after.seq - began.seq);
    }
    assert_eq!(keeper.said().contains("Solana had settled no batch for"), two_gear);
    let last = stands(&n, "sell_tusd", if kept(&n)["order"]["intent"] == first.as_str() { "" } else { &first });
    let leaves = state(&n)["of"]["leaves"].as_array().unwrap().len();
    let said = offers(&n, &network, &w, FlowSide::Buy, [2, 3]);
    println!("after {days} quiet days: {said}");
    stands(&n, "sell_tusd", &last);
    let paid = state(&n);
    assert_eq!(num(&paid["cleared"]["filled"]), 2);
    let usd = amm::note_asset(PoolEnv::of(n.m()).unwrap().unwrap().amm.asset);
    assert!(w.find(&paid).0.iter().any(|(i, o)| {
        *i as usize >= leaves && o.note.asset_id == usd && o.note.amount > 0
            && (said["waits"] == true || said["goods"] == hex::encode(o.note.commitment()))
    }), "the visitor must open its new tUSD payout: {said}");
    let (seq, _) = n.still();
    drop(keeper);
    if two_gear {
        n.of.say(Word::Freeze);
        let end = n.see().freezes_after().unwrap();
        n.l1.warp_slots_rpc(end + 1 - n.see().slot).unwrap();
        assert_eq!(until("the watchtower to freeze it", || Some(n.see()).filter(|s| s.frozen)).seq, seq);
    }
}

#[test]
fn quiet_days_on_the_lottery() {
    quiet_days(false, 2);
}

#[test]
fn quiet_days_on_the_clock_that_waits() {
    quiet_days(true, 1);
}
