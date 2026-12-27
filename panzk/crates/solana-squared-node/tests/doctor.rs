// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the distributed preflight as a separate process. This server implements
//! just GET /status and getMultipleAccounts, with no way to send transactions.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use dsig_solana_wire::{bridge_vault as vault, keccak::HostKeccak256};
use serde_json::{Value, json};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{ClusterManifest, L1ExecutionKind, NetworkManifest};
use solana_squared_node::l1::clean::Programs;

fn serve(mut socket: TcpStream, owner: &str, header: &[u8]) -> bool {
    socket.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
    let mut reader = BufReader::new(&socket);
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap() == 0 {
        return false;
    }
    let route = line.split_whitespace().nth(1).unwrap().to_owned();
    let mut len = 0;
    loop {
        line.clear();
        if reader.read_line(&mut line).unwrap() <= 2 { break }
        if let Some(n) = line.to_lowercase().strip_prefix("content-length:") {
            len = n.trim().parse().unwrap();
        }
    }
    let reply = if route.ends_with("/status") {
        let mut now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_micros() as u64;
        let mut build = option_env!("SSQ_COMMIT").unwrap_or("0123456789abcdef");
        match route.as_str() {
            "/behind/status" => now -= 35_000_000,
            "/ahead/status" => now += 35_000_000,
            "/other/status" => build = "abcdef0123456789",
            _ => {}
        }
        json!({"ok":{"build":build,"unix_us":now}})
    } else {
        let mut body = vec![0; len];
        reader.read_exact(&mut body).unwrap();
        let q: Value = serde_json::from_slice(&body).unwrap();
        assert_eq!(q["method"], "getMultipleAccounts");
        let account = |data: &[u8], executable| json!({
            "owner":owner, "lamports":1, "executable":executable, "data":[STANDARD.encode(data),"base64"]
        });
        let keys = q["params"][0].as_array().unwrap();
        let values = if keys[0] == owner {
            vec![account(&[], route != "/missing")]
        } else if keys.len() == 2 {
            vec![account(header, false), account(&10u64.to_le_bytes(), false)]
        } else {
            vec![account(header, false)]
        };
        json!({"jsonrpc":"2.0","id":q["id"],"result":{"value":values}})
    }.to_string();
    write!(socket, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reply}", reply.len()).unwrap();
    true
}

fn run(path: &Path, owner: &str, data: &[u8], l1_dir: Option<&Path>, prepare: impl FnOnce(&str), success: bool) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    prepare(&format!("http://{addr}"));
    let result = std::thread::scope(|scope| {
        scope.spawn(|| while serve(listener.accept().unwrap().0, owner, data) {});
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_solana-squared"));
        cmd.args(["doctor", "--manifest"]).arg(path).env_remove("SOLANA_SQUARED_L1_RPC_URL");
        if let Some(dir) = l1_dir {
            cmd.env("SSQ_L1_DIR", dir);
        }
        let output = cmd.output();
        drop(TcpStream::connect(addr).unwrap());
        output.unwrap()
    });
    let text = format!("{}{}", String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
    assert_eq!(result.status.success(), success, "{text}");
    text
}

fn point(m: &mut NetworkManifest, url: &str) {
    m.sequencer_url = url.into();
    m.light_client_url = format!("{url}/");
    for member in &mut m.members {
        member.endpoint = url.into();
    }
    m.watchtower_urls = vec![url.into()];
    m.l1_rpc_url = url.into();
}

#[test]
fn doctor_checks_the_deployment_and_reports_independent_failures_together() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 2, max_rounds: 1, ticket_bits: 1, tickets: 0, pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut m = made.manifest;
    let owner = bs58::encode(m.program_id().unwrap()).into_string();
    let mut header = vec![0; vault::VAULT_SPACE];
    header[..8].copy_from_slice(vault::VAULT_SEED);
    let exec_name = solana_squared_node::l1::execution_name(&m).unwrap();
    header[vault::V_EXECUTION..vault::V_EXECUTION + 32].copy_from_slice(&exec_name);
    let missing_rooms = made.network.with_file_name("missing-rooms");

    let mut cluster = ClusterManifest::load(&made.cluster).unwrap();
    let good = run(&made.cluster, &owner, &header, None, |url| {
        cluster.l1_rpc_url = url.into();
        for n in &mut cluster.nodes {
            n.public_url = format!("{url}/{}", n.unit_name);
        }
        cluster.save(&made.cluster).unwrap();
    }, true);
    for label in ["prover-0 /status build", "clock skew", "is executable", "execution and VK digests match", "local VK matches the manifest"] {
        assert!(good.contains(label), "{good}");
    }

    m.execution = L1ExecutionKind::in_room(format!("open:{}", "42".repeat(32)));
    let bad = run(&made.network, &owner, &header, Some(&missing_rooms), |url| {
        point(&mut m, url);
        m.l1_rpc_url = format!("{url}/missing");
        m.members[0].endpoint = format!("{url}/behind");
        m.members[1].endpoint = format!("{url}/ahead");
        m.members[2].endpoint = format!("{url}/other");
        m.members[3].endpoint = "http://127.0.0.1:0".into();
        m.save(&made.network).unwrap();
    }, false);
    for label in ["FAIL  committee-2 /status build", "FAIL  committee-3 /status", "outside the window", "missing or not executable", "another ledger", "missing artifacts", "SSQ_L1_DIR"] {
        assert!(bad.contains(label), "missing {label} in {bad}");
    }

    // A custody vault stores two circuit pins, not the legacy execution field.
    let p = Programs {
        stake: [10; 32], decider: [11; 32], batch_verifiers: Vec::new(), batch_circuit: [12; 32], escape_circuit: [13; 32],
        epoch_key_hash: [14; 32], force_window: 2, forced_fee: 0, seal_window_log2: 0, crossing: None, escape_verifier: None, allow_forced_public_tx: false,
    };
    let addr = m.vault_address().unwrap();
    let mut empty = [0; vault::VAULT_V3_LEN];
    empty[..8].copy_from_slice(vault::VAULT_SEED);
    let mut v = vault::VaultV3::from_bytes(&empty).unwrap();
    v.authority = m.authority_pubkey().unwrap();
    v.namespace = m.namespace().unwrap();
    v.decider_program = p.decider;
    v.trampoline_program = [15; 32];
    m.trampoline_program_id_hex = hex::encode(v.trampoline_program);
    v.vk_hash = vault::settle_vk_hash_v3(&HostKeccak256, &p.decider, &p.batch_circuit, &addr);
    v.escape_vk_hash = vault::escape_vk_hash_v3(&HostKeccak256, &p.decider, &p.escape_circuit, &addr);
    v.lag_slots = 1;
    v.force_window = 2;
    v.wind_slots = 3;
    m.custody = Some(p);
    for wrong in [false, true] {
        v.escape_vk_hash[0] ^= u8::from(wrong);
        let text = run(&made.network, &owner, &v.to_bytes(), Some(&missing_rooms), |url| {
            point(&mut m, url);
            m.save(&made.network).unwrap();
        }, false); // The prover directory is still missing.
        let expect = if wrong { "pinned circuits" } else { "batch and escape VK digests match" };
        assert!(text.contains(expect), "{text}");
    }
}
