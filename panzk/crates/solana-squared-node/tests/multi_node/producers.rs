// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared localnet up --profile samasika`: what somebody sees who starts a network of four producers with one command, reads it at the light client's address as the
//! web app does, and sends it a sealed order.

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use solana_squared_node::l1::decode_transaction;
use solana_squared_node::slots::{Asks, Payer};
use solana_squared_node::tibe::TibeSender;
use solana_squared_node::wire::read_lane;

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
        let (url, vault) = (n.gateway.clone(), n.m().vault_address().unwrap());
        let ciphertext = text(&body["flowCiphertext"]).to_owned();
        let start = Instant::now();
        let (elapsed, root) = std::thread::scope(|scope| {
            let http = scope.spawn(move || await_swap(&url, vault, &body));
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

    // The default network publishes one master key. The light client gives
    // the sender the lane and anchor of the open round, without key columns.
    let sender = TibeSender::new(n.m()).unwrap();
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
        assert_eq!(columns["mode"], "lattice_tibe");
        let lane = read_lane(&mut BinReader::new(&unhex(&columns["lane_hex"]))).unwrap();
        let anchor = unhex(&columns["anchor_hex"]).try_into().unwrap();
        let tape = solana_squared_node::cli::fresh_secret().unwrap();
        let sealed = sender.seal_offline(lane, &anchor, &addr(&alice), &blind_payload(&hidden), tape).unwrap();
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
    assert_eq!(ask("GET", &format!("{}/network", n.gateway), None).unwrap()["settledBy"], "proof");
    println!("{:.1?}: it is on L1", begun.elapsed());
}

/// Count signatures as the runtime charges them, including failed calls.
/// A balance delta would count the rent held between two settlements.
fn paid(n: &Net) -> (u64, u64) {
    let request = json!({"jsonrpc":"2.0","id":1,"method":"solanasquared_cost","params":[]});
    let (status, reply) = http("POST", &n.m().l1_rpc_url, &[("Content-Type", "application/json")], Some(request.to_string().as_bytes()));
    assert_eq!(status, 200);
    let body: Value = serde_json::from_reader(reply.into_reader()).unwrap();
    let result = &body["result"];
    (num(&result["transactions"]), num(&result["fees"]))
}

/// SETTLE names the first batch's record even with no exits. Its signed
/// header names the last batch. Read it before LiteSVM evicts the transaction.
fn idle_payment(n: &Net, first: u64) -> (u64, Pubkey) {
    let program = Pubkey::new_from_array(n.l1.program_id);
    let vault = Pubkey::new_from_array(n.vault());
    let record = Pubkey::find_program_address(&[bridge::BATCH_SEED, vault.as_ref(), &first.to_le_bytes()], &program).0;
    let rpc = &n.l1.rpc;
    let list = rpc.call("getSignaturesForAddress", json!([record.to_string()])).unwrap();
    for row in list.as_array().unwrap().iter().filter(|s| s.get("err") == Some(&Value::Null)) {
        let sig = text(&row["signature"]);
        let tx = rpc.call("getTransaction", json!([sig, {"encoding": "base64", "maxSupportedTransactionVersion": 1}])).unwrap();
        assert_eq!(tx["meta"].get("err"), Some(&Value::Null), "{sig}");
        let raw = STANDARD.decode(text(&tx["transaction"][0])).unwrap();
        let msg = decode_transaction(&raw).unwrap().message;
        let keys = msg.static_account_keys();
        for ix in msg.instructions() {
            if keys[ix.program_id_index as usize] != program || ix.data.first() != Some(&bridge::SETTLE) {
                continue;
            }
            let account = |i: usize| keys[ix.accounts[i] as usize];
            let h = Header::from_bytes(ix.data[1..=HEADER_BYTES].try_into().unwrap());
            assert_eq!((account(1), account(2), h.instance), (vault, record, n.vault()));
            let payer = keys[0];
            assert_eq!(account(0), payer, "settler and fee payer differ in {sig}");
            let fee = num(&tx["meta"]["fee"]);
            assert!(fee > 0, "no fee in {sig}");
            println!("SETTLE {first}..={} payer {payer} fee {fee} signature {sig}", h.seq);
            return (h.seq, payer);
        }
    }
    panic!("no successful SETTLE for the record of batch {first}");
}

/// A producer can report BatchSettledOnL1 after seeing the same header
/// already settled by a peer (SettlementOp::Ours). Only the payer counts.
fn idle_coverage(payments: &[(u64, u64, Pubkey)], payers: &BTreeMap<Pubkey, &str>, dry: &BTreeSet<u64>) -> Result<(), String> {
    let (mut joined, mut covered) = (0, 0);
    for &(first, last, payer) in payments {
        let Some(&by) = payers.get(&payer) else { return Err(format!("unknown payer {payer} for {first}..={last}")) };
        if by == "producer-1" {
            return Err(format!("unfunded {by} paid for {first}..={last}"));
        }
        joined += usize::from(last > first);
        // Only the last maker has first turn to submit the span.
        if dry.contains(&last) {
            println!("{by} paid for {first}..={last} ending in producer-1's block");
            covered += 1;
        }
    }
    if joined == 0 || covered == 0 {
        return Err(format!("{joined} joined, {covered} taken over"));
    }
    Ok(())
}

#[test]
fn idle_takeover_requires_a_peer_payment_for_the_last_maker() {
    let [empty, peer, other] = [1, 2, 3].map(|i| Pubkey::new_from_array([i; 32]));
    let payers = BTreeMap::from([(empty, "producer-1"), (peer, "producer-2")]);
    let dry = BTreeSet::from([7]);
    let check = |first, last, payer| idle_coverage(&[(first, last, payer)], &payers, &dry);
    check(6, 7, peer).unwrap();
    assert!(check(6, 7, empty).is_err());
    assert!(check(6, 7, other).is_err());
    assert!(check(7, 8, peer).is_err());
    assert!(check(7, 7, peer).is_err());
    // A real takeover must not hide a second payment by the empty purse.
    assert!(idle_coverage(&[(6, 7, peer), (8, 9, empty)], &payers, &BTreeSet::from([7, 9])).is_err());
}

#[test]
fn idle_five_producers_and_an_empty_purse() {
    assert!(std::env::var_os(solana_squared_node::l1::RPC_URL).is_none_or(|url| url.is_empty()), "this test requires its own LiteSVM");
    let n = Net::with_lease(Some(2_400), |o| {
        o.execution = L1ExecutionKind::in_room("open");
        o.producers = vec![30, 25, 20, 15, 10];
        (o.slot_len, o.provers, o.max_seqs, o.pool) = (4, 2, 160, false);
    }, |m| {
        // Still votes and produces with its staked key. The separate payer
        // is a new local account to which nobody sends any lamports.
        let path = m.keys_dir.join("unfunded.key");
        std::fs::write(&path, hex::encode([0x91u8; 32])).unwrap();
        for (i, file) in m.producers.iter().enumerate() {
            let mut c = RoleConfig::load(file).unwrap();
            c.poll_interval_ms = 50;
            c.round_timeout_ms = 500;
            if i == 1 {
                c.payer_key_file = Some(path.clone());
            }
            c.save(file).unwrap();
        }
    });
    assert!(n.m().execution.takes_roots());
    let empty = addr(&n.key("unfunded.key"));
    assert_eq!(n.l1.balance(&empty).unwrap(), 0);
    let producers: Vec<_> = n.of.processes.iter().filter(|p| p.name == "sequencer" || p.name.starts_with("producer-")).collect();
    assert_eq!(producers.len(), 5);
    let mut payers = BTreeMap::new();
    for p in &producers {
        let c = RoleConfig::load(n.of.dir.join(format!("{}.toml", p.name))).unwrap();
        let payer = Pubkey::new_from_array(addr(&load_ed25519_signing_key(c.payer_key_file.unwrap()).unwrap()));
        let index = c.producer_index.unwrap();
        assert_eq!(index == 1, p.name == "producer-1");
        assert_eq!(index == 1, payer.to_bytes() == empty);
        assert!(payers.insert(payer, p.name.as_str()).is_none(), "shared payer {payer}");
        println!("{} pid {} producer {index} payer {payer}", p.name, n.of.pid(&p.name).unwrap());
    }
    let events: Vec<_> = producers.iter().map(|p| Events::of(&p.url)).collect();
    // A proof or a block can occupy the state machine while we poll it.
    // Retry that response only. Stop warping the clock while it is busy.
    let status = |url: &str| {
        until("status", || match ask("GET", &format!("{url}/status"), None) {
            Ok(v) => Some(v),
            Err(e) if e == "the state machine is busy" => None,
            Err(e) => panic!("status of {url}: {e}"),
        })
    };
    let step = || {
        std::thread::sleep(Duration::from_millis(140));
        n.l1.warp_slots_rpc(8).unwrap()
    };
    // Measure a singleton by letting its idle budget expire, before
    // accelerating a full two hours at 400 ms per L1 slot.
    let start = n.see().seq;
    let before = paid(&n);
    until("the first empty batch", || {
        step();
        (num(&status(&n.sequencer)["next_seq"]) > start).then_some(())
    });
    n.l1.warp_slots_rpc(301).unwrap();
    let first = until("the timeout to settle", || Some(n.see()).filter(|s| s.seq > start));
    let base = paid(&n);
    println!("singleton control: {} batches, {} transactions, {} lamports", first.seq - start, base.0 - before.0, base.1 - before.1);
    assert!(first.seq > start);
    let (mut slot, mut seq) = (first.slot, first.seq);
    let mut dry = BTreeSet::new();
    let mut payments = Vec::new();
    let began = Instant::now();
    while slot - first.slot < 18_000 {
        let s = n.see();
        // Use a fast lottery clock. When proof work falls behind, let
        // LiteSVM tick at the validator rate until the next settlement.
        let pending = num(&status(&n.sequencer)["next_seq"]).saturating_sub(s.seq);
        slot = if pending >= 6 || pending > 0 && s.slot >= s.last_settled_slot + s.lease_slots / 2 {
            std::thread::sleep(Duration::from_millis(200));
            s.slot
        } else {
            step()
        };
        assert!(!s.frozen && s.freezes_after().is_none_or(|end| s.slot <= end));
        if seq < s.seq {
            while seq < s.seq {
                let (last, payer) = idle_payment(&n, seq);
                assert!((seq..s.seq).contains(&last) && last - seq < 4, "range {seq}..={last}, vault at {}", s.seq);
                payments.push((seq, last, payer));
                seq = last + 1;
            }
            println!("idle +{} slots, settled through {}, cost {:?}", slot - first.slot, seq - 1, paid(&n));
        }
        // Remember only final blocks. The light client serves the last
        // eight and a single slot can have competing winners.
        if let Some(bs) = status(&n.gateway)["producers"]["blocks"].as_array() {
            dry.extend(bs.iter().filter(|b| b["producer"] == 1 && b["final"] == true).filter_map(|b| b["seq"].as_u64()));
        }
        assert!(began.elapsed() < Duration::from_secs(1_500));
    }
    let end = paid(&n);
    let count = seq - first.seq;
    // A cold first settlement can include competing payments and setup.
    // Also compare with the steady pre-grouping run under the same load.
    let single = (base.1 - before.1) / (first.seq - start);
    // 25 settled singly in 5,471 transactions on the pre-grouping code.
    let previous = 29_721_200 / 25;
    println!("2 h, {count} batches, {} transactions, {} lamports, control {single} per batch, previous {previous}, dry maker {dry:?}", end.0 - base.0, end.1 - base.1);
    assert!(count >= 12 && end.1 - base.1 < count * previous);
    assert!(end.0 - base.0 < count * 5_471 / 25);
    assert_eq!(n.l1.balance(&empty).unwrap(), 0);
    for (node, feed) in producers.iter().zip(&events) {
        for (a, b, _) in super::roots::settlements(feed) {
            if a < first.seq || b >= seq { continue }
            assert!(a <= b && b - a < 4);
            if dry.contains(&b) {
                println!("{} reported {a}..={b} ending in producer-1's block", node.name);
            }
        }
    }
    idle_coverage(&payments, &payers, &dry).unwrap();
    let dry_node = producers.iter().find(|p| p.name == "producer-1").unwrap();
    let dry_status = status(&dry_node.url);
    assert_eq!(dry_status["l1"]["payer_hours_left"], 0);

    // A user joins. Accelerate only the draw for a submitted action.
    // Do not age the deposit at the lottery rate while the funded batch
    // is being proved. L1 still moves one slot every 400 ms throughout.
    let submit = |action| {
        let clock = SolanaRpcL1Client::from_manifest(n.m(), None, None).unwrap();
        std::thread::scope(|scope| {
            let (tx, rx) = std::sync::mpsc::channel::<()>();
            scope.spawn(move || {
                while let Err(std::sync::mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(Duration::from_millis(250)) {
                    clock.warp_slots_rpc(8).unwrap();
                }
            });
            let result = n.post("/submit", &serde_json::to_value(action).unwrap()).map(|v| num(&v["seq"]));
            drop(tx);
            result
        })
    };
    let alice = user(1);
    let a = account_of(&alice);
    let home = addr(&user(70));
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let create = || MempoolAction::CreateAccount {
        vk: vk_of(&VkDesc::Signer(addr(&alice))), commitment: COMMITMENT, number: 0, signer_pubkey_hex: Some(hex::encode(addr(&alice)))
    };
    let opened = until("create account", || match submit(create()) {
        Ok(seq) => Some(seq),
        Err(e) if e == "the state machine is busy" => None,
        Err(e) => panic!("create account: {e}"),
    });
    println!("account opened in {opened}");
    n.l1.deposit(50_000_000, &solana_key(&address_of(&a)), None).unwrap();
    until("Alice funded", || {
        let v = ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(&a)), None).ok()?;
        if !v.is_null() && num(&v["lamports"]) >= 50_000_000 {
            return Some(());
        }
        let l = n.see();
        if l.waited(l.inbox, l.slot).is_some_and(|age| age < 800) { step(); }
        None
    });
    let deposit = until("deposit settled", || {
        let l = n.see();
        (l.inbox == l.deposits_total_count).then_some(l.seq)
    });
    println!("deposit settled through {}", deposit - 1);
    // Catch a fresh empty suffix while its timer is running. Stop warping
    // immediately after the exit receipt. The following settlement must
    // include it even when there is no further draw.
    let first_idle = until("an idle batch", || {
        let l = n.see();
        let head = num(&status(&n.sequencer)["next_seq"]);
        if head == l.seq { step(); }
        // No other actions have been offered since the deposit.
        (1..4).contains(&head.saturating_sub(l.seq)).then_some(l.seq)
    });
    let exit = until("an exit", || {
        submit(n.transfer(n.salt(), &alice, To::Above(home), 2_000_000, None, num(&status(&n.sequencer)["next_slot"]))).ok()
    });
    let t = Instant::now();
    println!("exit receipt {exit}, idle since {first_idle}");
    until("exit settled", || (n.see().seq > exit).then_some(()));
    n.paid_out(exit, &[(home, 2_000_000)], &[RENT]);
    assert_eq!(n.l1.balance(&home).unwrap(), RENT + 2_000_000);
    let elapsed = t.elapsed();
    // From the receipt, do not consume a fresh 300-slot idle wait.
    assert!(elapsed < Duration::from_millis(300 * 400), "paid after {elapsed:?}");
    let (from, _, _) = until("settlement of the exit", || {
        events.iter().flat_map(super::roots::settlements).find(|&(_, b, _)| b == exit)
    });
    println!("exit {exit} paid in {elapsed:?} after receipt under proof from {from}");
    // If another block took so long to win that the previous run had
    // already timed out, a singleton is the only possible settlement.
    if from == exit {
        let idle = n.served(2, first_idle).header.tip.slot;
        let last = n.served(2, exit).header.tip.slot;
        assert!((last - idle) * n.m().slot_len >= 300 || exit - first_idle >= 4);
    }
}
