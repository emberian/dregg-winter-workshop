// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use http_body_util::BodyExt as _;

const VAULT: Key = [7; 32];

fn body() -> Value {
    json!({"until":"1", "spend":"ab".repeat(128), "flowCiphertext":"1234", "flowAdmit":"beef",
        "payout":{"commitment":"ab".repeat(32),"leafIndex":"0","body":"01","ciphertext":"02"}})
}

fn action(v: &Value) -> MempoolAction {
    super::super::swap_action(serde_json::from_value(v.clone()).unwrap())
}

fn submit(s: &Desk, tx: &mpsc::Sender<CoreCmd>, v: &Value) -> (Key, Key, Progress) {
    let a = action(v);
    let public = NodeCore::swap_fingerprint(&VAULT, &a).unwrap();
    let b = v.to_string();
    let id = key(&VAULT, "/swap", b.as_bytes());
    (id, public, s.submit(tx, id, public, b.len(), a).unwrap())
}

async fn read(r: Reply) -> (u16, Value) {
    assert_eq!(r.headers()["cache-control"], "no-store");
    (r.status().as_u16(), serde_json::from_slice(&r.into_body().collect().await.unwrap().to_bytes()).unwrap())
}

#[test]
fn wallet_and_producer_use_the_same_original_utf8_bytes() {
    let wire = r#"{"until":"7","memo":"snow 雪"}"#.as_bytes();
    assert_eq!(receipt(&[0xab; 32], "/swap", wire), "dabcdd0de9f6f14d0a2aaea420cccdcd7221ba1051739980688053968da37308");
    assert_eq!(receipt(&[0xab; 32], "/swap/keeper", wire), "c8a94e522560a32cbb77df35e75533f2722404778f04eef1fe1ed2760dc7a831");
}

#[test]
fn a_changed_keeper_opening_cannot_use_the_public_match() {
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowOrderSpec, FlowSide},
        flow_keeper::{FlowPayee, KeeperFillCap},
        shielded_amm,
    };
    let dir = tempfile::tempdir().unwrap();
    let cluster = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
        max_seqs: 2,
        first_epoch: Some(2),
        max_rounds: 1,
        ticket_bits: 1,
        ..crate::cli::KeygenOptions::new(dir.path().join("private"))
    })
    .unwrap();
    let pool = crate::book::PoolEnv::of(&cluster.manifest).unwrap().unwrap();
    let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 1, limit_tick: 80 };
    let collateral = pool.ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let mut cap = KeeperFillCap {
        venue_id: shielded_amm::flow_venue(&pool.shielded),
        spec,
        collateral_per_lot: collateral,
        amount: collateral,
        owner: [2; 32],
        salt: [3; 24],
        to: FlowPayee { money_owner: [4; 32], goods_owner: [5; 32], salt: [6; 24] },
    };
    let mut b = body();
    let cm = hex::encode(crate::flow_claim::escrow_of(&pool, &cap));
    b["spend"] = json!("00".repeat(96) + &cm);
    b["payout"]["commitment"] = json!(cm);
    let public = action(&b);
    assert!(valid_opening(Some(&pool), &public));
    b["keeperCap"] = json!(hex::encode(cap.to_bytes()));
    let original = action(&b);
    assert!(valid_opening(Some(&pool), &original));
    cap.to.goods_owner[0] ^= 1;
    b["keeperCap"] = json!(hex::encode(cap.to_bytes()));
    let changed = action(&b);
    assert_eq!(NodeCore::swap_fingerprint(&VAULT, &original), NodeCore::swap_fingerprint(&VAULT, &changed));
    assert!(!valid_opening(Some(&pool), &changed));
}

#[tokio::test]
async fn keeper_route_survives_restart_and_rebinds_only_exact_answers() {
    let (outer, inner) = (key(&VAULT, "/swap/keeper", b"original"), key(&VAULT, "/swap", b"stripped"));
    let s = Desk::default();
    s.bind_gateway(outer, inner);
    let dir = tempfile::tempdir().unwrap();
    s.snapshot(VAULT).unwrap().write(dir.path()).unwrap();
    assert!(matches!(Desk::open(dir.path(), VAULT).progress(outer), Progress::Forward(k) if k == inner));
    let v = json!({"receipt":hex::encode(inner),"state":"included","seq":"9","ok":{"waits":true}});
    let (code, result) = read(forwarded(outer, inner, StatusCode::OK, v.to_string().into())).await;
    assert_eq!(code, 200);
    assert_eq!(result["receipt"], hex::encode(outer));
    assert_eq!(result["ok"], v["ok"]);
    let (code, result) = read(forwarded(outer, [7; 32], StatusCode::OK, v.to_string().into())).await;
    assert_eq!(code, 202);
    assert_eq!(result["pending"]["state"], "unknown");
    assert!(result.get("ok").is_none());
    let bad = json!({"pending":{"receipt":hex::encode(inner),"state":"received"},"ok":{"waits":true}});
    let (_, result) = read(forwarded(outer, inner, StatusCode::ACCEPTED, bad.to_string().into())).await;
    assert!(result.get("ok").is_none());
}

#[tokio::test]
async fn arrival_is_not_inclusion_even_if_the_core_says_ok() {
    let s = Desk::default();
    let (tx, mut rx) = mpsc::channel(1);
    let (id, public, p) = submit(&s, &tx, &body());
    let waiting = json!({"pending":{"receipt":hex::encode(id),"state":"received"}});
    assert_eq!(read(p.answer(id)).await, (202, waiting.clone()));
    assert_eq!(read(submit(&s, &tx, &body()).2.answer(id)).await, (202, waiting));
    let CoreCmd::Rpc { reply, .. } = rx.try_recv().unwrap() else { panic!() };
    assert!(rx.try_recv().is_err(), "a repeat must not enqueue another order");
    reply.send(RpcResponse::Ok(json!({"taken":true}))).unwrap();
    assert!(matches!(s.progress(id), Progress::Unknown));
    let rests = json!({"waits":true, "met":false, "until":"1"});
    s.included(public, 9, &rests);
    assert_eq!(read(s.progress(id).answer(id)).await, (200, json!({"ok":rests,"state":"included","receipt":hex::encode(id),"seq":"9"})));
    let paid = json!({"money":"01".repeat(32),"goods":"02".repeat(32),"clearing_tick":42});
    s.included(public, 12, &paid);
    s.included(public, 10, &rests);
    assert!(matches!(s.progress(id), Progress::Included(12, v) if v == paid));
    // An exact prior answer precedes admission, even after expiry and
    // with no room left in the submission queue.
    drop(rx);
    assert!(matches!(submit(&s, &tx, &body()).2, Progress::Included(12, v) if v == paid));
}

#[test]
fn a_late_plain_refusal_after_gossip_cannot_reject_an_order() {
    let s = Desk::default();
    let (tx, mut rx) = mpsc::channel(1);
    let (id, public, _) = submit(&s, &tx, &body());
    let CoreCmd::Rpc { reply, .. } = rx.try_recv().unwrap() else { panic!() };
    super::super::Listener { tx: reply, gossiped: true }.answer(RpcResponse::Err("note spent before".into()));
    assert!(matches!(s.progress(id), Progress::Unknown));
    submit(&s, &tx, &body());
    let CoreCmd::Rpc { reply, .. } = rx.try_recv().unwrap() else { panic!() };
    reply.send(RpcResponse::Err("the note is spent".into())).unwrap();
    assert!(matches!(s.progress(id), Progress::Unknown));
    s.included(public, 13, &json!({"pendingSelfSettle":true}));
    assert!(matches!(s.progress(id), Progress::Included(13, _)));
}

#[tokio::test]
async fn lost_receiver_and_gossip_are_ambiguous_but_refusal_is_definite() {
    for (why, state) in [(None, "unknown"), (Some("it may have run: other producers have it"), "unknown"), (Some("invalid proof"), "rejected")] {
        let s = Desk::default();
        let (tx, mut rx) = mpsc::channel(1);
        let (id, _, _) = submit(&s, &tx, &body());
        let CoreCmd::Rpc { reply, .. } = rx.try_recv().unwrap() else { panic!() };
        if let Some(e) = why {
            reply.send(RpcResponse::Err(e.into())).unwrap();
        } else {
            drop(reply);
        }
        let (status, v) = read(s.progress(id).answer(id)).await;
        assert!(v.get("ok").is_none());
        if state == "unknown" {
            assert_eq!((status, &v["pending"]["state"]), (202, &json!("unknown")));
        } else {
            assert_eq!(status, 400);
            assert_eq!(v, json!({"error":"invalid proof","receipt":hex::encode(id),"state":"rejected"}));
        }
    }
}

#[test]
fn busy_never_installs_an_arrival_and_missing_after_restart_is_unknown() {
    let s = Desk::default();
    let (tx, mut rx) = mpsc::channel(1);
    tx.try_send(CoreCmd::Stop).ok().unwrap();
    let id = [1; 32];
    let busy = s.submit(&tx, id, [2; 32], 10, action(&body())).unwrap_err();
    assert_eq!(busy.status(), 429);
    assert!(matches!(s.progress(id), Progress::Unknown));
    rx.try_recv().unwrap();
    let (id, public, _) = submit(&s, &tx, &body());
    let dir = tempfile::tempdir().unwrap();
    s.snapshot(VAULT).unwrap().write(dir.path()).unwrap();
    let after = Desk::open(dir.path(), VAULT);
    assert!(matches!(after.progress(id), Progress::Unknown));
    after.included(public, 3, &json!({"waits":true}));
    after.snapshot(VAULT).unwrap().write(dir.path()).unwrap();
    assert!(matches!(Desk::open(dir.path(), VAULT).progress(id), Progress::Included(3, _)));
    assert!(matches!(Desk::open(dir.path(), [8; 32]).progress(id), Progress::Unknown));
    std::fs::write(dir.path().join("swap-receipts-v1.json"), b"{").unwrap();
    assert!(matches!(Desk::open(dir.path(), VAULT).progress(id), Progress::Unknown));
}

#[test]
fn same_escrow_is_not_the_same_packet_or_public_request() {
    let s = Desk::default();
    let (tx, _rx) = mpsc::channel(4);
    let mut b = body();
    b["keeperCap"] = json!("one-private-opening");
    let (id, public, _) = submit(&s, &tx, &b);
    s.included(public, 2, &json!({"waits":true}));
    let bytes = b.to_string();
    assert_ne!(id, key(&VAULT, "/swap/keeper", bytes.as_bytes()));
    assert_ne!(id, key(&[1; 32], "/swap", bytes.as_bytes()));
    b["keeperCap"] = json!("another-private-opening");
    let changed = key(&VAULT, "/swap", b.to_string().as_bytes());
    assert_ne!(id, changed);
    assert!(matches!(s.progress(changed), Progress::Unknown));
    b["until"] = json!("2");
    let (_, other, p) = submit(&s, &tx, &b);
    assert_ne!(public, other);
    assert!(matches!(p, Progress::Received));
    let snapshot = serde_json::to_string(&s.snapshot(VAULT).unwrap()).unwrap();
    assert!(!snapshot.contains("private-opening") && !snapshot.contains("flowAdmit") && !snapshot.contains("beef"));
}

#[test]
fn ambiguous_busy_and_eviction_never_grant_a_retry_or_revive_a_refusal() {
    let mut p = Packet::new(&VAULT, &body());
    assert_eq!(p.step(|_, _| Some((429, json!({"error":"it may have run: busy"})))), Observation::Unknown);
    assert!(p.sent());
    let mut s = State::default();
    let id = [8; 32];
    put(&mut s.bindings, id, Target::Public([9; 32]), 1);
    put(&mut s.refused, id, "late".into(), 2);
    assert!(matches!(s.progress(&id, 2), Progress::Rejected(_)));
    assert!(matches!(s.progress(&id, 1 + LIFETIME), Progress::Unknown));
    s.bindings.clear();
    assert!(matches!(s.progress(&id, 2), Progress::Unknown));
}

#[test]
fn busy_then_first_answer_lost_only_polls_after_possible_delivery() {
    let mut p = Packet::new(&VAULT, &body());
    let bytes = body().to_string();
    let id = p.receipt.clone();
    assert_eq!(
        p.step(|path, b| {
            assert_eq!((path, b), ("/swap", bytes.as_bytes()));
            Some((429, json!({"error":"swap queue busy"})))
        }),
        Observation::Busy
    );
    assert_eq!(
        p.step(|path, b| {
            assert_eq!((path, b), ("/swap", bytes.as_bytes()));
            None
        }),
        Observation::Unknown
    );
    for (status, v) in [
        (400, json!({"error":"spent", "state":"rejected","receipt":id})),
        (202, json!({"ok":{"money":"1"},"pending":{"receipt":id,"state":"received"}})),
        (200, json!({"ok":{"waits":true},"receipt":"wrong","state":"included","seq":"2"})),
    ] {
        assert_eq!(
            p.step(|path, b| {
                assert_eq!(path, STATUS);
                assert_eq!(lookup(b), Some(key(&VAULT, "/swap", bytes.as_bytes())));
                Some((status, v))
            }),
            Observation::Unknown
        );
    }
    assert_eq!(
        p.step(|path, _| {
            assert_eq!(path, STATUS);
            Some((200, json!({"ok":{"waits":true},"receipt":id,"state":"included","seq":"2"})))
        }),
        Observation::Included { seq: 2, result: json!({"waits":true}) }
    );
}

#[tokio::test]
async fn the_http_deadline_does_not_cancel_an_unread_submission() {
    let desk = Desk::default();
    let (tx, mut rx) = mpsc::channel(1);
    let v = body();
    let a = action(&v);
    let bytes = v.to_string();
    let id = key(&VAULT, "/swap", bytes.as_bytes());
    let public = NodeCore::swap_fingerprint(&VAULT, &a).unwrap();
    let r = tokio::time::timeout(Duration::from_secs(1), desk.arrive(&tx, id, public, bytes.len(), a)).await.unwrap();
    assert_eq!(read(r).await, (202, json!({"pending":{"receipt":hex::encode(id),"state":"received"}})));
    // The caller went away before the core even took the command.
    let CoreCmd::Rpc { req: RpcRequest::SubmitAction { action }, reply } = rx.try_recv().unwrap() else { panic!() };
    assert_eq!(NodeCore::swap_fingerprint(&VAULT, &action), Some(public));
    let rests = json!({"waits":true,"until":"1","met":false});
    desk.included(public, 9, &rests);
    reply.send(RpcResponse::Ok(rests.clone())).unwrap();
    assert_eq!(read(desk.progress(id).answer(id)).await, (200, json!({"ok":rests,"receipt":hex::encode(id),"state":"included","seq":"9"})));
}

#[test]
fn count_and_byte_limits_apply_even_with_a_free_core_slot() {
    let desk = Desk::default();
    let (tx, _rx) = mpsc::channel(PENDING + 2);
    let a = action(&body());
    for n in 0..PENDING {
        let mut id = [0; 32];
        id[..8].copy_from_slice(&(n as u64).to_be_bytes());
        assert!(matches!(desk.submit(&tx, id, id, 1, a.clone()), Ok(Progress::Received)));
    }
    let absent = [0xff; 32];
    assert_eq!(desk.submit(&tx, absent, absent, 1, a.clone()).unwrap_err().status(), 429);
    assert!(matches!(desk.progress(absent), Progress::Unknown));
    let fresh = Desk::default();
    assert_eq!(fresh.submit(&tx, absent, absent, IN_FLIGHT_BYTES + 1, a).unwrap_err().status(), 429);
    assert!(matches!(fresh.progress(absent), Progress::Unknown));
    assert_eq!(tx.capacity(), 2);
}

#[test]
fn matching_metadata_alone_cannot_make_a_batch_answer() {
    for bad in [
        Value::Null,
        json!({}),
        json!({"taken":true}),
        json!({"waits":true,"pendingSelfSettle":true}),
        json!({"waits":false}),
        json!({"money":"aa".repeat(32),"goods":"aa".repeat(32)}),
        json!({"money":"aa","goods":"ab"}),
        json!({"pendingSelfSettle":true,"escrowCm":"zz"}),
        json!({"waits":true,"met":"yes"}),
    ] {
        let mut packet = Packet::new(&VAULT, &body());
        let id = packet.receipt.clone();
        let v = json!({"ok":bad, "receipt":id, "state":"included", "seq":"1"});
        assert_eq!(packet.step(|_, _| Some((200, v))), Observation::Unknown);
        assert!(packet.sent());
    }
    for ok in [
        json!({"waits":true,"met":false}),
        json!({"waits":false,"met":false,"again":"renew"}),
        json!({"pendingSelfSettle":true,"escrowCm":"ab".repeat(32)}),
        json!({"money":"01".repeat(32),"goods":"02".repeat(32)}),
    ] {
        assert!(order_result(&ok));
    }
}

#[test]
fn missing_gateway_binding_never_sends_an_outer_keeper_digest() {
    let (outer, inner) = ([7; 32], [8; 32]);
    let desk = Desk::default();
    assert!(desk.gateway_query(outer).is_none());
    desk.bind_gateway(outer, inner);
    desk.bind_gateway(inner, inner);
    let dir = tempfile::tempdir().unwrap();
    desk.snapshot(VAULT).unwrap().write(dir.path()).unwrap();
    let after = Desk::open(dir.path(), VAULT);
    for id in [outer, inner] {
        let (target, q) = after.gateway_query(id).unwrap();
        assert_eq!(target, inner);
        assert_eq!(lookup(&q), Some(inner));
        assert!(!String::from_utf8_lossy(&q).contains(&hex::encode(outer)));
    }
    after.lock().bindings.remove(&outer);
    assert!(after.gateway_query(outer).is_none());
    assert!(after.gateway_query(inner).is_some());
    assert!(Desk::open(dir.path(), [6; 32]).gateway_query(outer).is_none());
}

#[tokio::test]
async fn only_matching_definite_refusal_can_retire_a_registered_keeper_job() {
    let (id, inner) = ([2; 32], [3; 32]);
    let refused = json!({"receipt":hex::encode(inner),"state":"rejected","error":"invalid spend"});
    let r = forwarded(id, inner, StatusCode::BAD_REQUEST, refused.to_string().into());
    assert!(definite_refusal(&r, id));
    assert!(!definite_refusal(&r, inner));
    for v in [
        json!({"error":"invalid spend"}),
        json!({"receipt":hex::encode(id),"state":"rejected","error":"wrong order"}),
        json!({"receipt":hex::encode(inner),"state":"rejected","error":"it may have run: not here"}),
        json!({"receipt":hex::encode(inner),"state":"rejected","error":"uncertain","pending":{}}),
    ] {
        let r = forwarded(id, inner, StatusCode::BAD_REQUEST, v.to_string().into());
        assert!(!definite_refusal(&r, id));
        let (status, v) = read(r).await;
        assert_eq!(status, 202);
        assert_eq!(v["pending"]["state"], "unknown");
    }
}

#[tokio::test]
async fn upstream_busy_cannot_reopen_a_delegated_order() {
    let (keeper, public) = ([1; 32], [2; 32]);
    let busy = || bytes::Bytes::from_static(br#"{"error":"swap queue busy"}"#);
    let remote = forwarded(keeper, public, StatusCode::TOO_MANY_REQUESTS, busy());
    assert!(!definite_refusal(&remote, keeper));
    assert_eq!(read(remote).await, (202, json!({"pending":{"receipt":hex::encode(keeper),"state":"unknown"}})));
    // The raw public send can relay a busy front. It cannot convey a
    // producer-local non-enqueue marker over the wire.
    let ordinary = forwarded(public, public, StatusCode::TOO_MANY_REQUESTS, busy());
    assert!(!definite_refusal(&ordinary, public));
    assert_eq!(ordinary.status(), StatusCode::TOO_MANY_REQUESTS);
}

/// Two queued orders can give identical status histories even though only
/// one core sent a response. Neither path warrants another submission.
/// Exercise the packet and both receipt stores, without simulating payment.
#[tokio::test]
async fn two_received_orders_can_go_unknown_and_later_resolve_independently() {
    late_no_trade(json!({"waits":false,"met":false,"rolledBack":true})).await;
}

#[tokio::test]
async fn a_withdrawal_survives_a_saved_snapshot_but_not_a_missing_one() {
    late_no_trade(json!({"waits":false,"met":false,"withdrawn":true})).await;
}

async fn late_no_trade(result: Value) {
    async fn poll(packet: &mut Packet, gateway: &Desk, producer: &Desk) -> Observation {
        let id = lookup(&serde_json::to_vec(&json!({"receipt":packet.receipt})).unwrap()).unwrap();
        let (inner, query) = gateway.gateway_query(id).unwrap();
        let (code, v) = read(producer.progress(inner).answer(inner)).await;
        let reply = read(forwarded(id, inner, StatusCode::from_u16(code).unwrap(), v.to_string().into())).await;
        packet.step(|path, bytes| {
            assert_eq!(path, STATUS, "a status check attempted to submit an order");
            assert_eq!(bytes, query.as_ref());
            Some(reply)
        })
    }

    let gateway = Desk::default();
    let producer = Desk::default();
    let (tx, mut rx) = mpsc::channel(2);
    let mut other = body();
    other["until"] = json!("2");
    let mut pair = vec![];
    for order in [body(), other] {
        let mut packet = Packet::new(&VAULT, &order);
        let (id, public, queued) = submit(&producer, &tx, &order);
        gateway.bind_gateway(id, id);
        let response = read(queued.answer(id)).await;
        assert_eq!(packet.step(|path, bytes| {
            assert_eq!(path, "/swap");
            assert_eq!(key(&VAULT, path, bytes), id);
            Some(response)
        }), Observation::Received);
        for _ in 0..3 {
            assert_eq!(poll(&mut packet, &gateway, &producer).await, Observation::Received);
        }
        pair.push((packet, public));
    }
    assert_ne!(pair[0].1, pair[1].1);
    let CoreCmd::Rpc { reply: lost, .. } = rx.try_recv().unwrap() else { panic!() };
    let CoreCmd::Rpc { reply, .. } = rx.try_recv().unwrap() else { panic!() };
    drop(lost);
    super::super::Listener { tx: reply, gossiped: true }.answer(RpcResponse::Err("local refusal".into()));
    for (packet, _) in &mut pair {
        assert_eq!(poll(packet, &gateway, &producer).await, Observation::Unknown);
    }
    let saved = tempfile::tempdir().unwrap();
    let restart = |desk: Desk, name: &str| {
        let dir = saved.path().join(name);
        std::fs::create_dir(&dir).unwrap();
        desk.snapshot(VAULT).unwrap().write(&dir).unwrap();
        drop(desk);
        Desk::open(&dir, VAULT)
    };
    let (gateway, producer) = (restart(gateway, "gateway"), restart(producer, "producer"));
    for (packet, _) in &mut pair {
        // Match the observed poll count without depending on a wall clock.
        for _ in 1..223 {
            assert_eq!(poll(packet, &gateway, &producer).await, Observation::Unknown);
        }
        assert!(packet.sent());
    }
    assert!(rx.try_recv().is_err());

    // Only an exact late callback can resolve its own side of the pair.
    producer.included(pair[1].1, 19, &result);
    // The replayed gateway must preserve the certified no-trade result
    // and the exact receipt. No second submission or payout is implied.
    let producer = restart(producer, "after-no-trade");
    let id = lookup(&serde_json::to_vec(&json!({"receipt":pair[1].0.receipt})).unwrap()).unwrap();
    let (inner, _) = gateway.gateway_query(id).unwrap();
    let (code, answer) = read(producer.progress(inner).answer(inner)).await;
    assert_eq!(code, 200);
    let gateway_reply = forwarded(id, inner, StatusCode::OK, answer.to_string().into());
    assert_eq!(read(gateway_reply).await, (200, json!({
        "receipt":pair[1].0.receipt, "state":"included", "seq":"19", "ok":result
    })));
    assert_eq!(poll(&mut pair[0].0, &gateway, &producer).await, Observation::Unknown);
    assert_eq!(poll(&mut pair[1].0, &gateway, &producer).await, Observation::Included { seq: 19, result });
    // A crash can leave the binding on disk without its latest update.
    // Neither that snapshot nor a completely empty store licenses a POST.
    let stale = Desk::open(&saved.path().join("producer"), VAULT);
    let missing = Desk::open(&saved.path().join("missing"), VAULT);
    for desk in [stale, missing] {
        assert_eq!(poll(&mut pair[1].0, &gateway, &desk).await, Observation::Unknown);
        assert!(pair[1].0.sent());
    }
    let paid = json!({"money":"01".repeat(32),"goods":"02".repeat(32)});
    producer.included(pair[0].1, 21, &paid);
    assert_eq!(poll(&mut pair[0].0, &gateway, &producer).await, Observation::Included { seq: 21, result: paid });
    assert!(rx.try_recv().is_err());
}
