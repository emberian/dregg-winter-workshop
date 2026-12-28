// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the operator procedure in the guide. The founder provisions the committee
//! identities. Four separate processes generate the Flow key, and three open a sum.
//! This path publishes the aggregate curve. It does not use price-only preprocessing.

use super::*;
use panzk_zkvm::solana_squared::flow_handover::ceremony::Public;
use std::fs;
use std::io::{BufRead, BufReader};
use std::net::SocketAddr;
use std::process::{Command, Stdio};

const NODE: &str = env!("CARGO_BIN_EXE_solana-squared");

fn operators(dir: &Path) -> Public {
    let network = dir.join("network.toml");
    let keys = dir.join("keys");
    let member = |i| dir.join(format!("operator-{i}"));
    let manifest = NetworkManifest::load(&network).unwrap();
    let pool = manifest.genesis_pool.as_ref().unwrap();
    assert_eq!(manifest.members.len(), 4);
    assert!(pool.flow_epoch_key_hex.is_none() && pool.flow_share_keys_hex.is_none());
    assert!(!pool.zero_leak_clearing);
    for i in 0..4 {
        assert!(!keys.join(format!("committee-{i}.flow.key")).exists());
    }

    // The relay announces its own listening socket. Nothing else connects before
    // the four members arrive with their signed registrations.
    let mut relay = Command::new(NODE)
        .args(["flow-ceremony", "relay", "--listen", "127.0.0.1:0", "--seats", "4"])
        .stdout(Stdio::piped()).spawn().unwrap();
    let mut endpoint = String::new();
    BufReader::new(relay.stdout.take().unwrap()).read_line(&mut endpoint).unwrap();
    let addr: SocketAddr = endpoint.trim().parse().expect("the relay's bound address");
    assert!(addr.ip().is_loopback() && addr.port() != 0);
    let mut clients = (0..4).map(|i| {
        Command::new(NODE)
            .args(["flow-ceremony", "join", "--relay", endpoint.trim(), "--attempt", "genesis-1"])
            .arg("--network").arg(&network)
            .arg("--identity").arg(keys.join(format!("committee-{i}.ed25519.key")))
            .arg("--out-dir").arg(member(i))
            .spawn().unwrap()
    }).collect::<Vec<_>>();
    let statuses = clients.iter_mut().map(|c| c.wait().unwrap()).collect::<Vec<_>>();
    let status = relay.wait().unwrap();
    assert!(status.success() && statuses.iter().all(|s| s.success()), "relay {status}, operators {statuses:?}");

    // Compare all four public results before installing any of them. No member
    // copies its Flow secret to the cluster's common keys directory.
    let pin = fs::read_to_string(member(0).join("flow.digest")).unwrap();
    let public = fs::read(member(0).join("flow.public")).unwrap();
    let installed = fs::read(member(0).join("network.toml")).unwrap();
    let agreed = Public::from_bytes(hex::decode(&pin).unwrap().try_into().unwrap(), &public).unwrap();
    assert_eq!(agreed.instance(), manifest.vault_address().unwrap());
    assert_eq!((agreed.key().num_seats(), agreed.key().threshold_weight), (4, 3));
    let mut expected = manifest;
    let pool = expected.genesis_pool.as_mut().unwrap();
    pool.flow_epoch_key_hex = Some(hex::encode(agreed.key().to_bytes()));
    pool.flow_share_keys_hex = Some(hex::encode(agreed.checks().to_bytes()));
    for i in 0..4 {
        let dir = member(i);
        assert_eq!(fs::read_to_string(dir.join("flow.digest")).unwrap(), pin);
        assert!(fs::read(dir.join("flow.public")).unwrap() == public);
        assert!(fs::read(dir.join("network.toml")).unwrap() == installed);
        assert_eq!(fs::read_dir(dir.join("keys")).unwrap().count(), 1);
    }
    assert_eq!(NetworkManifest::load(member(0).join("network.toml")).unwrap(), expected);
    for i in 0..4 {
        let path = dir.join(format!("committee-{i}.toml"));
        let mut role = RoleConfig::load(&path).unwrap();
        let name = format!("committee-{i}.flow.key");
        assert_eq!(role.flow_secret_file, Some(keys.join(&name)));
        let own = member(i).join("keys").join(name);
        assert!(own.is_file());
        role.flow_secret_file = Some(own);
        role.save(&path).unwrap();
    }
    fs::write(network, installed).unwrap();
    agreed
}

fn operator_network(extra: &[&str]) -> (Net, Value) {
    let dir = tempfile::tempdir().unwrap();
    let status = Command::new(NODE)
        .args(["keygen", "--defer-flow", "--provers", "1", "--base-port", &free_ports().to_string()])
        .args(extra).arg("--out-dir").arg(dir.path()).status().unwrap();
    assert!(status.success());
    let agreed = operators(dir.path());
    let options = LocalnetOptions { binary: Some(NODE.into()), ..LocalnetOptions::new(dir.path()) };
    let n = Net::of(localnet_up(&options).unwrap(), dir);
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    assert_eq!(network["settledBy"], "proof");
    assert!(unhex(&network["flow"]["epochKey"]) == agreed.key().to_bytes());
    n.still();
    n.of.stop("committee-3").unwrap();
    (n, network)
}

#[test]
fn independent_flow_operators_clear_with_one_member_away() {
    let (n, network) = operator_network(&[]);
    let sk = [0x41; 32];
    let buyer = Notes { sk, wallet: Wallet::from_seed(&[0x92; 32], &pool5_pk_prf(&sk)) };
    n.post("/faucet", &json!({ "address": hex::encode(buyer.payee(1).0) })).unwrap();
    let state = || ask("GET", &format!("{}/state", n.gateway), None).unwrap();
    let seq = orders_cross_by_their_sum(&n, &network, &buyer, &state);
    // The clients found the change and both payouts. Check the actual L1 vault
    // and the batch served by the remaining members before the fourth rejoins.
    let settled = n.see();
    assert!(!settled.frozen && settled.seq > seq);
    let header = n.served(0, seq).header;
    assert_eq!(header.seq, seq);
    for i in 1..3 {
        assert_eq!(n.served(i, seq).header, header);
    }
    assert_eq!(n.served(0, settled.seq - 1).header.post_state[..], settled.state[..]);
    n.of.start("committee-3").unwrap();
    assert_eq!(n.served(3, seq).header, header);
}

/// Check the observable conclusions of Aurora's walrasianClearingTick_optimal
/// and clear48Orders_matches_walrasian against the gateway. The two wallets
/// know the submitted limits. Do not use the node's aggregate or tick search
/// to compute the expected demand, supply or matched volume.
pub(super) fn check_clearing(cleared: &Value, orders: &[&FlowOrderSpec]) {
    use panzk_zkvm::solana_squared::flow_curve::FLOW_TICKS;
    assert!((1..=48).contains(&orders.len()));
    assert!(orders.iter().all(|o| usize::from(o.limit_tick) < FLOW_TICKS && o.lot_qty <= (1 << 30)));
    let flow = &cleared["flow"];
    assert_eq!(num(&flow["seq"]), num(&cleared["seq"]));
    assert_eq!(num(&flow["orders"]), orders.len() as u64);
    let tick = usize::try_from(num(&flow["tick"])).unwrap();
    let matched = num(&flow["lots"]);
    assert!(tick < FLOW_TICKS);
    let demand = |t: usize| orders.iter()
        .filter(|o| o.side == FlowSide::Buy && t <= usize::from(o.limit_tick))
        .map(|o| o.lot_qty).sum::<u64>();
    let supply = |t: usize| orders.iter()
        .filter(|o| o.side == FlowSide::Sell && usize::from(o.limit_tick) <= t)
        .map(|o| o.lot_qty).sum::<u64>();
    assert_eq!(matched, demand(tick).min(supply(tick)));
    for t in 0..FLOW_TICKS {
        // A plateau can have many volume maximizers. Only the first
        // nonpositive inter-tick gap is the clearing tick.
        assert_eq!(demand(t + 1) > supply(t), t < tick, "gap at {t}, gateway tick {tick}");
        assert!(demand(t).min(supply(t)) <= matched, "more lots could trade at {t}");
    }
}

/// The staged web gate supplies the production wallet and local prover. Both
/// wallets explicitly choose trade-now. Losing a response must never cause a
/// third order, even after a process restart or a committee handover.
#[test]
#[ignore = "FLOW_RECEIPT_TEST=1 node --test scripts/check-build.mjs from dreggference/web"]
fn lost_keeper_reply_recovers_against_solanas_vault() {
    let stage = PathBuf::from(std::env::var_os("FLOW_RECEIPT_STAGE").expect("use the staged web gate"));
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../dreggference/web/scripts/flow-receipt-e2e.mjs");
    let (n, network) = operator_network(&["--relays", "0", "--first-epoch", "10"]);
    let end = num(&network["flow"]["proofWindow"]["endExclusive"]);
    assert_eq!(end, 10);
    let restart = || {
        let (next, _) = n.still();
        until("producer recorded settlement", || (n.status()["unsettled"] == 0).then_some(()));
        n.of.stop("sequencer").unwrap();
        n.of.start("sequencer").unwrap();
        assert_eq!(n.still().0, next);
        let window = &n.status()["flow_window"];
        assert_eq!(num(&window["next_seq"]), next);
        assert_eq!(num(&window["end_exclusive"]), end);
        assert_eq!(window["covered"], next < end);
        next
    };
    let run = |phase: &str| {
        let status = Command::new("node").arg(&script).arg(&stage).arg(&n.gateway)
            .arg(&n.m().l1_rpc_url).arg(hex::encode(n.vault())).arg(phase).status().unwrap();
        assert!(status.success(), "wallet phase {phase} failed: {status}");
    };
    run("fund");
    n.still();
    run("submit");
    // Recover the resting bid and keeper material from the producer WAL.
    // No client resubmission, even to ask for an idempotent answer.
    let resting = restart();
    assert!(resting < end);
    run("cross");
    until("both orders to clear", || {
        let s = ask("GET", &format!("{}/state", n.gateway), None).ok()?;
        (s["cleared"]["filled"] == 2).then_some(())
    });
    // Recover the opened sum too. The wallet relies only on the L1 read
    // and account opening, regardless of the producer's reply cache.
    let after = restart();
    run("recover");
    let read = |name: &str| -> Value { serde_json::from_slice(&fs::read(stage.join(name)).unwrap()).unwrap() };
    let receipt = read("credit.json");
    let c = &receipt["cleared"];
    let buy = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 1000, limit_tick: 80 };
    let sell = FlowOrderSpec { side: FlowSide::Sell, lot_qty: 1000, limit_tick: 50 };
    check_clearing(c, &[&buy, &sell]);
    let seq = num(&c["seq"]);
    assert!(resting <= seq && seq < end && seq < after);
    let check = |result: &Value| {
        let settled = n.see();
        assert!(!settled.frozen && settled.seq > seq);
        assert_eq!(settled.seq, num(&result["settlements"]));
        assert_eq!(settled.state[..], unhex(&result["root"]));
        let header = n.served(0, settled.seq - 1).header;
        assert_eq!(header.post_state[..], settled.state[..]);
        for i in 1..3 {
            assert_eq!(n.served(i, settled.seq - 1).header, header);
        }
    };
    check(&receipt);
    assert_eq!(n.see().roster.to_handoff().unwrap().epoch, 0);
    n.of.start("committee-3").unwrap();
    assert_eq!(n.served(3, seq).header, n.served(0, seq).header);
    run("renew");
    n.still();
    let sk = [0x51; 32];
    let filler = Notes { sk, wallet: Wallet::from_seed(&[0x82; 32], &pool5_pk_prf(&sk)) };
    for i in 1..=10 {
        if n.see().seq > 10 { break; }
        n.post("/faucet", &json!({ "address": hex::encode(filler.payee(i).0) })).unwrap();
        n.still();
    }
    assert!(n.see().roster.to_handoff().unwrap().epoch > 0);
    assert_eq!(n.status()["flow_window"]["covered"], false);
    run("handover");
    check(&read("after.json"));
    fs::write(stage.join("receipt.ok"), b"verified").unwrap();
}
