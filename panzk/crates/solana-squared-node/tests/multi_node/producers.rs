// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared localnet up --profile samasika`: what somebody sees who starts a network of four producers with one command, reads it at the light client's address as the
//! web app does, and sends it a sealed order.

use std::process::Command;

use solana_squared_node::slots::{Asks, Payer, SlotSender};

use super::*;

/// What the light client says.
fn seen(n: &Net) -> Value {
    ask("GET", &format!("{}/status", n.gateway), None).unwrap()
}

/// Real TCP and wall time, separate from the deterministic timing gate.
/// Read locks from the producers' WebSockets while the HTTP caller still
/// waits for execution. Let each accepted trade settle by proof on L1.
#[test]
fn five_producers_lock_flow_over_tcp() {
    let n = Net::with(|o| {
        o.two_gear = true;
        o.producers = vec![30, 25, 20, 15, 10];
        o.slot_len = 1;
        o.seats = 16;
        o.provers = 1;
        o.max_seqs = 32;
        o.execution = L1ExecutionKind::in_room("open");
    });
    let events: Vec<_> = n.m().producers.as_ref().unwrap().list.iter()
        .map(|p| Events::of(p.endpoint.trim_end_matches('/'))).collect();
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    assert_eq!(network["settledBy"], "proof");
    let usd = PoolEnv::of(n.m()).unwrap().unwrap().amm.asset;
    let mut samples = Vec::new();
    for i in 0..4u8 {
        let sk = [0x41 + i; 32];
        let wallet = Notes { sk, wallet: Wallet::from_seed(&[0x92 + i; 32], &pool5_pk_prf(&sk)) };
        n.post("/faucet", &json!({ "address": hex::encode(wallet.payee(1).0) })).unwrap();
        let (seq, _) = n.still();
        let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
        let (notes, tree) = wallet.find(&state);
        let (side, asset, give, limit) = if i % 2 == 0 { (FlowSide::Buy, NATIVE, 1_000_000_000, 80) } else { (FlowSide::Sell, usd, 200_000_000, 50) };
        let input = notes.iter().find(|m| m.1.note.asset_id == amm::note_asset(asset)).unwrap();
        let (body, _, _) = order(&n, &network, &wallet, &state, input, &tree, side, give, limit, [2, 3]);
        let url = format!("{}/swap", n.gateway);
        let ciphertext = text(&body["flowCiphertext"]).to_owned();
        let start = Instant::now();
        let (elapsed, root) = std::thread::scope(|scope| {
            let http = scope.spawn(move || ask("POST", &url, Some(&body)));
            let lock = || events.iter().find_map(|e| e.seen.lock().unwrap().iter().find_map(|v| match v {
                WsEvent::BlindBatchLocked { seq: s, blind_root_hex, .. } if *s == seq => Some(blind_root_hex.clone()),
                _ => None,
            }));
            while lock().is_none() && !http.is_finished() && start.elapsed() < PATIENCE {
                std::thread::sleep(Duration::from_millis(5));
            }
            let elapsed = start.elapsed();
            http.join().unwrap().unwrap();
            (elapsed, lock().expect("no WebSocket lock for the order"))
        });
        // A crossing can take a second batch to clear the sum. Identify
        // inclusion by the ciphertext in the exact batch that locked.
        let msg = json!({ "from": PeerId::Client(1), "msg": WireMsg::FetchBody { batch_root_hex: root.clone() } });
        let headers = [("Content-Type", "application/json"), ("Authorization", &n.bearer[..])];
        let body = until("a producer to show the locked order", || {
            let (status, reply) = http("POST", &format!("{}/peer", n.sequencer), &headers, Some(msg.to_string().as_bytes()));
            let response: Value = serde_json::from_reader(reply.into_reader()).unwrap();
            assert_eq!(status, 200, "{response}");
            let answers: Vec<WireMsg> = serde_json::from_value(response["ok"].clone()).unwrap();
            answers.into_iter().find_map(|a| match a {
                WireMsg::BatchBody { body } => Some(solana_squared_node::core::Body::from_wire(&body).unwrap()),
                _ => None,
            })
        });
        assert_eq!(hex::encode(body.blind.root()), root);
        assert_eq!(body.blind.lane.seq, seq);
        let inputs = PublicPart::from_bytes(&body.public).unwrap();
        assert!(inputs.items.iter().any(|x| matches!(&x.action, MempoolAction::FlowCurveOrder { flow_ciphertext_wire_hex, .. } if flow_ciphertext_wire_hex == &ciphertext)));
        let status = n.status();
        let block = status["producers"]["blocks"].as_array().unwrap().iter().find(|b| b["seq"] == seq).unwrap();
        println!("TCP /swap to lock, seq {seq}, proposer {}, view {}: {elapsed:?}", block["producer"], block["fast_view"]);
        samples.push(elapsed);
        assert_eq!(block["gear"], "scheduled");
    }
    samples.sort();
    println!("TCP Flow lock samples {samples:?}, median {:?}", (samples[1] + samples[2]) / 2);
    let (before, _) = n.still();
    assert!(before >= 9, "the initial deposits, four faucet payments and four orders must settle");
    let (slot, length) = (n.see().slot, num(&n.status()["chain"]["length"]));
    std::thread::sleep(Duration::from_secs(60));
    let after = n.see();
    assert!(after.slot > slot);
    assert_eq!((after.seq, num(&n.status()["chain"]["length"])), (before, length));
    println!("TCP idle 60s: {} L1 slots and no new blocks or settlements", after.slot - slot);
}

#[test]
fn one_command_starts_four_producers() {
    let dir = tempfile::Builder::new().prefix("solana-squared-net-").tempdir().unwrap();
    let binary = env!("CARGO_BIN_EXE_solana-squared");
    // Keep these CLI networks above the other localnets and below Linux's ephemeral ports.
    let base_port = super::block(32_000, 8, 96, &["127.0.0.1"]);
    let begun = Instant::now();
    let done = Command::new(binary)
        .args(["localnet", "up", "--profile", "samasika", "--provers", "1", "--no-agent", "--base-port", &base_port.to_string()])
        .arg("--dir")
        .arg(dir.path())
        .arg("--program")
        .arg(vault_program())
        .output()
        .unwrap();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    println!("the network is up after {:.1?}", begun.elapsed());
    let n = Net::of(LocalnetHandle::open(dir.path()).unwrap(), dir);
    assert_eq!(n.m().l1_rpc_url, format!("http://127.0.0.1:{base_port}"));
    let all: Vec<&str> = n.of.processes.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(all.iter().filter(|p| p.starts_with("producer-") || **p == "sequencer").count(), 4, "{all:?}");
    // Each has its stake on L1.
    let l1 = n.see();
    let stakes: Vec<u64> = n.m().producers.as_ref().unwrap().list.iter().map(|p| p.stake).collect();
    assert_eq!((l1.staked, l1.stakers.len()), (stakes.iter().sum(), 4));

    let alice = user(1);
    let a = account_of(&alice);
    let create = MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(addr(&alice))), commitment: COMMITMENT, number: 0, signer_pubkey_hex: Some(hex::encode(addr(&alice))) };
    let r = n.post("/submit", &serde_json::to_value(create).unwrap()).unwrap();
    println!("{:.1?}: an account in batch {}", begun.elapsed(), r["seq"]);
    let has = || ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(&a)), None).ok().filter(|v| !v.is_null()).map(|v| num(&v["lamports"]));
    until("the account at the light client", || has().map(drop));
    n.l1.deposit(50_000_000, &solana_key(&address_of(&a)), None).unwrap();
    until("the deposit", || has().filter(|l| *l == 50_000_000));
    println!("{:.1?}: a deposit", begun.elapsed());

    let v = until("final blocks at the light client", || Some(seen(&n)).filter(|v| v["producers"]["final"]["seq"].as_u64() >= Some(1)));
    let of = &v["producers"];
    assert_eq!(of["list"].as_array().unwrap().iter().map(|p| num(&p["stake"])).collect::<Vec<_>>(), stakes);
    assert!(num(&of["final"]["signed"]) >= num(&of["final"]["needed"]));
    assert!(n.m().two_gear.is_some());
    assert!(of["blocks"].as_array().unwrap().iter().all(|b| b["gear"] == "scheduled" && b["fast_view"].is_u64() && b["slot_proof_checked"] == false && b["producer"].as_u64() < Some(4)));

    // Sealed to the round that is open, with the keys that the light client passes on, each checked against the manifest.
    let sender = SlotSender::new(n.m()).unwrap();
    let home = addr(&user(70));
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let prices = RoleConfig::load(n.of.dir.join("sequencer.toml")).unwrap().prices.as_prices();
    let seq = until("an order that its round takes", || {
        let next = ask("GET", &format!("{}/next", n.gateway), None).ok()?;
        next["sealed_round"]["takes"].as_bool().filter(|t| *t)?;
        let columns = ask("GET", &format!("{}/slot-keys", n.gateway), None).ok()?;
        let slot = num(&next["slot"]);
        let me = n.shown(&a);
        let hidden = n.transfer(n.salt(), &alice, To::Above(home), 2_000_000, Some(me.nonce + 1), slot);
        let by = Payer { key: &alice, account: a, commitment: COMMITMENT, nonce: me.nonce, slot };
        let asks = Asks { bits: transfer_bits(1, 1), tip: 0, prices };
        let sealed = sender.seal(&columns, &addr(&alice), &blind_payload(&hidden)).unwrap();
        let (lane, o) = (sealed.0, sender.order(&n.inst, &by, &asks, sealed).unwrap());
        let mut w = BinWriter::new();
        write_sealed_order(&mut w, &o);
        let order = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) };
        n.post("/submit", &serde_json::to_value(order).unwrap()).map_err(|e| println!("  again: {e}")).ok().map(|r| num(&r["seq"]))
    });
    println!("{:.1?}: a sealed order in batch {seq}", begun.elapsed());
    let b = until("the batch with what became of the order", || {
        ask("GET", &format!("{}/light/batch/{seq}", n.gateway), None).ok().filter(|b| !b["sealed"].is_null() && !b["final"].is_null())
    });
    assert_eq!(b["sealed"], json!({ "locked": 1, "opened": 1, "void": 0, "empty": 0 }));
    assert_eq!((&b["block"]["final"], &b["block"]["gear"], &b["final"]["seq"]), (&json!(true), &json!("scheduled"), &json!(seq)));
    let listed = seen(&n)["sealed"]["batches"].as_array().unwrap().iter().find(|x| x["seq"] == seq).cloned().unwrap();
    assert_eq!((&listed["locked"], &listed["opened"]), (&json!(1), &json!(1)));
    until("the batch to settle", || (n.see().seq > seq).then_some(()));
    println!("{:.1?}: it is on L1", begun.elapsed());
}
