// SPDX-License-Identifier: AGPL-3.0-or-later
//! Somebody on the way sees what a member of the committee sends to a sequencer, and sends the same bytes again: to the node that had them, and to its next life.

use std::time::Duration;

use serde_json::{Value, json};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{NetworkManifest, RoleConfig, load_ed25519_signing_key};
use solana_squared_node::net::{Daemon, spawn_daemon_with_shutdown};
use solana_squared_node::peers;
use solana_squared_node::wire::{PeerId, WireMsg};

fn post(node: &Daemon, said: &str, body: &[u8]) -> (u16, Value) {
    let r = ureq::post(&format!("http://{}/peer", node.addr)).timeout(Duration::from_secs(60)).set("Content-Type", "application/json").set("Authorization", said);
    match r.send_bytes(body) {
        Ok(a) | Err(ureq::Error::Status(_, a)) => (a.status(), serde_json::from_reader(a.into_reader()).unwrap()),
        Err(e) => panic!("{e}"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_members_message_is_taken_once() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let cfg = RoleConfig { bind_addr: "127.0.0.1:0".into(), ..RoleConfig::load(&made.sequencer).unwrap() };
    let key = load_ed25519_signing_key(&RoleConfig::load(&made.committee[0]).unwrap().secret_key_file.unwrap()).unwrap();
    let manifest: NetworkManifest = made.manifest;
    let vault = manifest.vault_address().unwrap();
    let me = PeerId::Committee(0);
    let message = |msg: WireMsg| {
        let body = serde_json::to_vec(&json!({ "from": me, "msg": msg })).unwrap();
        (peers::sign(&key, &vault, me, PeerId::Sequencer, &body), body)
    };
    let node = spawn_daemon_with_shutdown(cfg.clone(), manifest.clone()).await.unwrap();

    // The state machine has it once, whatever it says of it. Signed again it is another message.
    let vote = || message(WireMsg::CastVote { vote_wire_hex: "00".into() });
    let (said, body) = vote();
    let first = post(&node, &said, &body);
    assert_ne!(first.0, 409, "{first:?}");
    for _ in 0..3 {
        let (status, why) = post(&node, &said, &body);
        assert!(status == 409 && why["error"].as_str().unwrap().contains("taken already"), "{status} {why}");
    }
    let (again, _) = vote();
    assert_eq!(post(&node, &again, &body), first);

    // Another body under the signature does not use it up.
    let (said, body) = vote();
    assert_eq!(post(&node, &said, b"{}").0, 400);
    assert_eq!(post(&node, &said, &[&body[..], b" "].concat()).0, 401);
    assert_eq!(post(&node, &said, &body), first);

    // What everybody may ask is answered as often as it is asked.
    let (open, asks) = message(WireMsg::FetchHandoffs { from: 0 });
    let answer = post(&node, &open, &asks);
    assert_ne!(answer.0, 409);
    assert_eq!(post(&node, &open, &asks), answer);

    // The next life of the node has not seen it, and does not take it either.
    node.shutdown().await;
    let node = spawn_daemon_with_shutdown(cfg, manifest).await.unwrap();
    let (status, why) = post(&node, &said, &body);
    assert!(status == 409 && why["error"].as_str().unwrap().contains("before this node"), "{status} {why}");
    let (said, body) = vote();
    assert_eq!(post(&node, &said, &body), first);
    node.shutdown().await;
}
