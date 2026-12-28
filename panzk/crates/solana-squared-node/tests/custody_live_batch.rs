// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live multi-process custody batch settled on `vault_node.so` by a real `k = 18` `LastProof`
//! (`last_proof.so`, two-call `plan18`, direct verifier-owned `3,600 B` v1 staging).
//!
//! Spawns the full multi-process localnet (`l1-server`, `committee-0..3`, `sequencer`,
//! `light-client`, `watchtower`, `prover-0`), executes a real custody batch containing an L1
//! deposit, a signed 2-leg custody payment, and an L1 withdrawal/exit, settles via 3-of-4
//! committee approval + real `k = 18` `LastProof`, claims the exit on L1, and records every
//! chain-reported `getTransaction` result into `live-batch-transactions.jsonl` and
//! `live-batch-receipt.{json,md}`.
#![cfg(feature = "litesvm-backend")]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD as BASE64};
use dsig_lastproof::{circuit::Circuit, prover::Plan, wired};
use dsig_solana_wire::bridge_vault::{self as bridge, HEADER_BYTES, Header};
use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::closed::custody::custody_book;
use panzk_zkvm::solana_squared::step::settle::{LightProof, Opening as AccountOpening, light_verify};
use panzk_zkvm::solana_squared::step::{Keys, Ledger, Moves, Root, account, home_of, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use solana_address::Address as Pubkey;
use solana_message::VersionedMessage;
use solana_signer::Signer as _;
use solana_squared_node::book::flows_of;
use solana_squared_node::cli::{
    KeygenOptions, LocalnetHandle, LocalnetOptions, generate_cluster_configs, localnet_up,
};
use solana_squared_node::config::{
    L1ExecutionKind, NetworkManifest, RoleConfig, load_solana_keypair,
};
use solana_squared_node::l1::way_out::escape_pins;
use solana_squared_node::l1::{L1Action, L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client, decode_transaction};
use solana_squared_node::vault_program::circuits_named;
use solana_squared_node::wire::{
    BinReader, MempoolAction, PeerId, WireMsg, decode_availability, read_op_cert,
};

#[path = "custody_live_batch/programs.rs"]
mod programs;
#[path = "custody_live_batch/settled.rs"]
mod settled;

const PATIENCE: Duration = Duration::from_secs(900);
const COMMITMENT: Root = [1, 0, 0, 0];
const DEPOSIT_LAMPORTS: u64 = 10_000_000;
const PAYMENT_LAMPORTS: u64 = 4_000_000;
const EXIT_LAMPORTS: u64 = 1_500_000;

const SYSTEM_PROGRAM: &str = "11111111111111111111111111111111";
const COMPUTE_BUDGET_PROGRAM: &str = "ComputeBudget111111111111111111111111111111";

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn free_ports() -> u16 {
    let blocks = 125u16;
    let each = 96u16;
    let from = 20_000u16;
    let first = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port()
        % blocks;
    (0..blocks)
        .map(|i| from + ((first + i) % blocks) * each)
        .find(|&b| (0..each).all(|i| std::net::TcpListener::bind(("127.0.0.1", b + i)).is_ok()))
        .expect("free ports for custody live network")
}

fn account_of(k: &Keys) -> Root {
    home_of(&k.vk(), None, &COMMITMENT, 0)
}

fn hex_of(k: &Root) -> String {
    hex::encode(&wide(k)[..32])
}

fn num(v: &Value) -> u64 {
    v.as_u64()
        .or_else(|| v.as_str()?.parse().ok())
        .unwrap_or_else(|| panic!("not a number: {v}"))
}

fn unhex(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap_or_else(|| panic!("not hex: {v}"))).unwrap()
}

fn http(method: &str, url: &str, headers: &[(&str, &str)], body: Option<&[u8]>) -> (u16, Value) {
    let mut r = ureq::request(method, url).timeout(PATIENCE);
    for (k, v) in headers {
        r = r.set(k, v);
    }
    let resp = match body.map_or_else(|| r.clone().call(), |b| r.clone().send_bytes(b)) {
        Ok(a) | Err(ureq::Error::Status(_, a)) => a,
        Err(e) => panic!("{method} {url}: {e}"),
    };
    let status = resp.status();
    let v: Value = serde_json::from_reader(resp.into_reader())
        .unwrap_or_else(|e| panic!("{url} ({status}): {e}"));
    (status, v)
}

fn ask(method: &str, url: &str, body: Option<&Value>) -> Result<Value, String> {
    let bytes = body.map(|b| b.to_string().into_bytes());
    let (status, mut v) = http(method, url, &[], bytes.as_deref());
    match (status, v.get_mut("ok").map(Value::take)) {
        (200, Some(v)) => Ok(v),
        (200, None) => panic!("{url}: {v}"),
        _ => Err(v["error"]
            .as_str()
            .unwrap_or_else(|| panic!("{url}: {status}, {v}"))
            .to_string()),
    }
}

fn until<T>(what: &str, mut f: impl FnMut() -> Option<T>) -> T {
    let begun = Instant::now();
    loop {
        if let Some(x) = f() {
            return x;
        }
        assert!(begun.elapsed() < PATIENCE, "{what}: timed out after {PATIENCE:?}");
        std::thread::sleep(Duration::from_millis(100));
    }
}

struct LiveGuard {
    net: Option<LocalnetHandle>,
}

impl Drop for LiveGuard {
    fn drop(&mut self) {
        if let Some(net) = self.net.take() {
            if std::thread::panicking() {
                for p in &net.processes {
                    let log = fs::read_to_string(net.dir.join("logs").join(format!("{}.log", p.name)))
                        .unwrap_or_default();
                    let lines: Vec<_> = log.lines().collect();
                    eprintln!(
                        "--- {} (tail) ---\n{}",
                        p.name,
                        lines[lines.len().saturating_sub(40)..].join("\n")
                    );
                }
            }
            if let Err(e) = net.down() {
                eprintln!("warning: localnet down failed: {e}");
            }
        }
    }
}

fn served_batch(
    m: &NetworkManifest,
    bearer: &str,
    seq: u64,
) -> (Header, panzk_zkvm::solana_squared::operator::Certificate, panzk_zkvm::solana_squared::batch::Availability, Vec<u8>) {
    let msg = json!({
        "from": PeerId::Client(1),
        "msg": WireMsg::SampleDa { seq, include_full_data: true }
    });
    let url = format!("{}/peer", m.members[0].endpoint.trim_end_matches('/'));
    let answers = until("committee member to serve batch", || {
        let headers = [("Content-Type", "application/json"), ("Authorization", bearer)];
        let (status, v) = http("POST", &url, &headers, Some(msg.to_string().as_bytes()));
        assert_eq!(status, 200, "member 0 refused SampleDa({seq}): {v}");
        Some(serde_json::from_value::<Vec<WireMsg>>(v["ok"].clone()).unwrap())
            .filter(|l| !l.is_empty())
    });
    let [WireMsg::PublishDaStrip {
        header_bytes_hex,
        cert_wire_hex,
        availability_wire_hex,
        data_hex,
        ..
    }] = &answers[..]
    else {
        panic!("unexpected SampleDa response: {answers:?}");
    };
    let header: [u8; HEADER_BYTES] = hex::decode(header_bytes_hex).unwrap().try_into().unwrap();
    let cert = read_op_cert(&mut BinReader::new(&hex::decode(cert_wire_hex).unwrap())).unwrap();
    let availability = decode_availability(availability_wire_hex.as_slice()).unwrap();
    (Header::from_bytes(&header), cert, availability, data_hex.as_slice().to_vec())
}

fn shown_account(m: &NetworkManifest, bearer: &str, gateway: &str, key: &Root, vault: &L1VaultSnapshot) -> (Account, u64, u64) {
    let v = ask("GET", &format!("{gateway}/light/account/{}", hex_of(key)), None)
        .unwrap_or_else(|e| panic!("account {}: {e}", hex_of(key)));
    let bytes = unhex(&v["account_hex"]);
    let mut rest = &bytes[..];
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).expect("valid account");
    let seq = num(&v["seq"]);
    let (header, cert, availability, _) = served_batch(m, bearer, seq);
    assert_eq!(header.seq, seq);
    assert_eq!(header.inbox, vault.inbox, "the opened batch must have consumed the settled inbox prefix");
    assert_eq!(header.post_state.as_slice(), vault.state.as_slice(), "the certified root must be the one Solana accepted");
    let opening = AccountOpening::from_bytes(&unhex(&v["opening_hex"])).expect("opening");
    let walk = solana_squared_node::terms::read_steps(&unhex(&v["walk_hex"])).expect("walk");
    let handoff = m.handoff().unwrap();
    light_verify(&handoff, &LightProof { walk, header, cert, availability, opening }, key, &account)
        .expect("light proof must verify");
    let nonce = account.as_vk().map_or(0, |a| a.nonce);
    let lamports = net(&account.holds(), NATIVE) as u64;
    (account, nonce, lamports)
}

fn sign_leg(
    inst: &Root,
    k: &Keys,
    tx: &Root,
    key: &Root,
    delta: i64,
    nonce: u64,
    slot: u64,
) -> String {
    let m = Claim::Leg {
        tx: *tx,
        key: *key,
        commitment: COMMITMENT,
        moves: Moves::lamports(delta),
        before: COMMITMENT,
        vk: k.vk(),
        nonce,
        slot,
    }
    .digest(inst)
    .unwrap();
    hex::encode(k.sign(nonce, &m).unwrap().to_bytes())
}

fn list_sigs_newest_first(l1: &SolanaRpcL1Client, address: &Pubkey) -> Vec<String> {
    let mut out = Vec::new();
    let mut before = Value::Null;
    loop {
        let params = if before.is_null() {
            json!([address.to_string(), { "limit": 1000 }])
        } else {
            json!([address.to_string(), { "before": before, "limit": 1000 }])
        };
        let page = l1
            .rpc
            .call("getSignaturesForAddress", params)
            .unwrap()
            .as_array()
            .unwrap()
            .clone();
        if page.is_empty() {
            break;
        }
        for item in &page {
            out.push(item["signature"].as_str().unwrap().to_string());
        }
        if page.len() < 1000 {
            break;
        }
        before = page.last().unwrap()["signature"].clone();
    }
    out
}

fn parse_program_cu(logs: &[String], program: &str) -> Option<u64> {
    let prefix = format!("Program {program} consumed ");
    let mut sum = 0u64;
    let mut found = false;
    for line in logs {
        if let Some(rest) = line.strip_prefix(&prefix) {
            if let Some(n) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()) {
                sum += n;
                found = true;
            }
        }
    }
    found.then_some(sum)
}

#[derive(Debug, Clone)]
struct ClassifiedTx {
    index: usize,
    category: String,
    label: String,
    program_id: String,
    opcode: Option<u8>,
    tx_version: String,
    signature: String,
    slot: u64,
    wire_bytes: usize,
    payload_bytes: usize,
    stage_size: Option<usize>,
    write_offset: Option<usize>,
    compute_units_consumed: u64,
    program_cu: Option<u64>,
    fee_lamports: u64,
    fee_payer: String,
    fee_payer_balance_delta: i128,
    rent_delta_lamports: i128,
    principal_transfer_lamports: i128,
    user_payer_refund_lamports: i128,
}

fn classify_tx(
    index: usize,
    sig: &str,
    tx_json: &Value,
    tx_b64: &Value,
    vault_prog: &str,
    verifier_prog: &str,
    vault_acct: &str,
    exit_recipient: &str,
    user_payer: &str,
) -> (ClassifiedTx, Value) {
    let raw_b64 = tx_b64["transaction"][0].as_str().unwrap();
    let raw = BASE64.decode(raw_b64).unwrap();
    let decoded = decode_transaction(&raw).unwrap();
    let tx_version = match &decoded.message {
        VersionedMessage::Legacy(_) => "legacy",
        VersionedMessage::V0(_) => "v0",
        VersionedMessage::V1(_) => "v1",
    }
    .to_string();
    let keys = decoded.message.static_account_keys();
    let key_strs: Vec<String> = keys.iter().map(ToString::to_string).collect();
    let slot = tx_json["slot"].as_u64().unwrap();
    let meta = &tx_json["meta"];
    assert!(meta["err"].is_null(), "tx {sig} failed: {}", meta["err"]);
    let fee = meta["fee"].as_u64().unwrap();
    let cu = meta["computeUnitsConsumed"].as_u64().unwrap();
    let logs: Vec<String> = meta["logMessages"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect();
    let pre: Vec<u64> = meta["preBalances"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    let post: Vec<u64> = meta["postBalances"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert_eq!(pre.len(), keys.len(), "preBalances length mismatch on {sig}");
    assert_eq!(post.len(), keys.len(), "postBalances length mismatch on {sig}");

    // Find the primary non-System, non-ComputeBudget instruction.
    // Clean v3.1 settlement bundles OP_CLOSE_CONSUMED_INBOX (op=5) after OP_SETTLE (op=3);
    // keep OP_SETTLE as the primary instruction for classification.
    let mut primary_prog = SYSTEM_PROGRAM.to_string();
    let mut primary_op: Option<u8> = None;
    let mut payload_bytes = 0usize;
    let mut stage_size = None;
    let mut write_offset = None;
    for ix in decoded.message.instructions() {
        let p = &key_strs[ix.program_id_index as usize];
        if p != SYSTEM_PROGRAM && p != COMPUTE_BUDGET_PROGRAM {
            let op = ix.data.first().copied();
            if primary_prog == vault_prog && primary_op == Some(bridge::OP_SETTLE) {
                continue;
            }
            primary_prog = p.clone();
            primary_op = op;
            payload_bytes = if p == verifier_prog && primary_op == Some(251) {
                write_offset = Some(u32::from_le_bytes(ix.data[1..5].try_into().unwrap()) as usize);
                ix.data.len() - 5
            } else {
                ix.data.len()
            };
        }
    }

    if primary_prog == verifier_prog && primary_op == Some(250) {
        // The allocation gives the size independently of the writes and their order.
        use solana_system_interface::instruction::SystemInstruction;
        stage_size = decoded.message.instructions().iter().find_map(|ix| {
            if key_strs[ix.program_id_index as usize] != SYSTEM_PROGRAM {
                return None;
            }
            match bincode::deserialize(&ix.data).unwrap() {
                SystemInstruction::AllocateWithSeed { space, owner, .. } if owner.to_string() == verifier_prog =>
                    Some(usize::try_from(space).unwrap()),
                _ => None,
            }
        });
    }
    let (category, label) = if primary_prog == verifier_prog {
        match primary_op {
            Some(250) => ("staging", "STAGE_OPEN (op=250)".to_string()),
            Some(251) => ("staging", "STAGE_WRITE (op=251)".to_string()),
            Some(252) => ("close", "STAGE_CLOSE (op=252)".to_string()),
            Some(0) => ("verify", "VERIFY_CRANK_1 (op=0)".to_string()),
            Some(1) => ("verify", "VERIFY_CRANK_2 (op=1)".to_string()),
            Some(2) => ("close", "CLOSE_RECEIPT (op=2)".to_string()),
            Some(op) => ("verify", format!("VERIFIER_OP_{op}")),
            None => ("verify", "VERIFIER_EMPTY".to_string()),
        }
    } else if primary_prog == vault_prog {
        match primary_op {
            Some(bridge::OP_ENQUEUE) => ("deposit", "OP_ENQUEUE (deposit, op=2)".to_string()),
            Some(bridge::OP_SETTLE) => ("settle", "OP_SETTLE (vault_node.so, op=3)".to_string()),
            Some(bridge::OP_CLAIM_EXIT) => ("claim", "OP_CLAIM_EXIT (exit claim, op=4)".to_string()),
            Some(op) => ("vault", format!("VAULT_OP_{op}")),
            None => ("vault", "VAULT_EMPTY".to_string()),
        }
    } else {
        ("other", format!("PROGRAM_{primary_prog}"))
    };

    let program_cu = parse_program_cu(&logs, &primary_prog);
    // Exact chain-recorded fee-payer balance delta: post - pre.
    // For deposit/claim, vault/recipient principal movement is isolated from rent.
    let fee_payer_balance_delta = i128::from(post[0]) - i128::from(pre[0]);
    let vault_delta = key_strs
        .iter()
        .position(|k| k == vault_acct)
        .map(|i| i128::from(post[i]) - i128::from(pre[i]))
        .unwrap_or(0);
    let recipient_delta = key_strs
        .iter()
        .position(|k| k == exit_recipient)
        .map(|i| i128::from(post[i]) - i128::from(pre[i]))
        .unwrap_or(0);
    let principal_transfer = match category {
        "deposit" => vault_delta,
        _ => 0,
    };
    let exit_payout = if category == "claim" { recipient_delta } else { 0 };
    // In Clean v3.1, OP_SETTLE atomically bundles OP_CLOSE_CONSUMED_INBOX and refunds the
    // consumed deposit's inbox PDA rent directly to `user_payer` (`refund_to`).
    let user_payer_refund = if category == "settle" && key_strs[0] != user_payer {
        key_strs
            .iter()
            .position(|k| k == user_payer)
            .map(|i| i128::from(post[i]) - i128::from(pre[i]))
            .unwrap_or(0)
    } else {
        0
    };
    // Rent delta from fee-payer perspective (positive = rent locked, negative = rent reclaimed):
    // pre[0] - post[0] = fee + principal_transfer + rent_delta
    let rent_delta = (-fee_payer_balance_delta) - i128::from(fee) - principal_transfer;

    let mut raw_entry = tx_json.clone();
    raw_entry["signature"] = json!(sig);
    raw_entry["txIndex"] = json!(index);
    raw_entry["category"] = json!(category);
    raw_entry["label"] = json!(label);
    raw_entry["txVersion"] = json!(tx_version);
    raw_entry["wireBytes"] = json!(raw.len());
    raw_entry["payloadBytes"] = json!(payload_bytes);
    raw_entry["exitPayoutLamports"] = json!(exit_payout);
    raw_entry["userPayerRefundLamports"] = json!(user_payer_refund);
    raw_entry["txBase64"] = json!(raw_b64);

    let rec = ClassifiedTx {
        index,
        category: category.to_string(),
        label,
        program_id: primary_prog,
        opcode: primary_op,
        tx_version,
        signature: sig.to_string(),
        slot,
        wire_bytes: raw.len(),
        payload_bytes,
        stage_size,
        write_offset,
        compute_units_consumed: cu,
        program_cu,
        fee_lamports: fee,
        fee_payer: key_strs[0].clone(),
        fee_payer_balance_delta,
        rent_delta_lamports: rent_delta,
        principal_transfer_lamports: principal_transfer,
        user_payer_refund_lamports: user_payer_refund,
    };
    (rec, raw_entry)
}

#[test]
#[ignore = "boots a 9-process custody LastProof network and proves real k=18 batches (~26 GB RAM)"]
fn live_multiprocess_custody_batch_settles_with_last_proof() {
    run_live_multiprocess_custody_batch(false);
}

#[cfg(feature = "vulkan")]
#[test]
#[ignore = "boots a 9-process custody LastProof network whose prover is set to the GPU (RoleConfig.gpu) and proves real k=18 batches on it"]
fn live_multiprocess_custody_batch_settles_with_vulkan_last_proof() {
    run_live_multiprocess_custody_batch(true);
}

fn run_live_multiprocess_custody_batch(gpu: bool) {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lp_dir = manifest_dir.join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let sbf_dir = manifest_dir.join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts");

    let last_proof_name_str = fs::read_to_string(lp_dir.join("last_proof.name"))
        .expect("emit solift/last-proof-custody first")
        .trim()
        .to_string();
    let circuit: [u8; 32] = hex::decode(&last_proof_name_str)
        .unwrap()
        .try_into()
        .unwrap();
    let (
        vault_node_sha,
        vault_node_len,
        last_proof_sha,
        last_proof_len,
        last_proof_rows_sha,
        last_proof_rows_len,
        wired_18_plan_sha,
        wired_18_plan_len,
        stake_sha,
        trampoline_sha,
        escape_item_sha,
    ) = {
        let last_proof_so = fs::read(lp_dir.join("last_proof.so")).unwrap();
        let last_proof_rows = fs::read(lp_dir.join("last_proof.rows")).unwrap();
        let wired_18_plan = fs::read(lp_dir.join("wired-18.plan")).unwrap();
        let vault_node_so = fs::read(sbf_dir.join("vault_node.so")).unwrap();
        let stake_so = fs::read(sbf_dir.join("stake.so")).unwrap();
        let trampoline_so = fs::read(sbf_dir.join("trampoline.so")).unwrap();
        let escape_item_so = fs::read(sbf_dir.join("escape_item.so")).unwrap();

        // Verify circuit pin & verifier cap agreement before booting the network, then drop
        // `wired::Key` and the raw rows/ELFs so the test runner does not hold gigabytes of
        // prover state alongside `prover-0`'s k=18 LastProof prover.
        let parsed_circuit = Circuit::read(&last_proof_rows).unwrap();
        assert_eq!(parsed_circuit.k, 18, "expected k=18 custody circuit");
        let parsed_plan = Plan::read(std::str::from_utf8(&wired_18_plan).unwrap()).unwrap();
        let key = wired::Key::new(parsed_plan, parsed_circuit).unwrap();
        assert_eq!(key.name, circuit, "last_proof.name must match last_proof.rows + wired-18.plan");
        let cap = key.cap();
        assert!(
            last_proof_so.windows(cap.len()).any(|w| w == cap.as_slice()),
            "last_proof.so must commit to key.cap()"
        );

        // If SOLANA_SQUARED_BATCH_CIRCUIT / SOLANA_SQUARED_LAST_PROOF_SO are set in the environment,
        // verify they match the exact emitted custody artifacts; otherwise default to the emitted files
        // so the test is self-contained under the batch integrator as well.
        if let Ok(env_circuit) = std::env::var("SOLANA_SQUARED_BATCH_CIRCUIT") {
            assert_eq!(
                env_circuit.trim(),
                last_proof_name_str.as_str(),
                "SOLANA_SQUARED_BATCH_CIRCUIT must match dsig-v2/crates/dsig-lastproof/artifacts/last_proof.name"
            );
        }
        let lp_sha = sha256_hex(&last_proof_so);
        if let Ok(env_so) = std::env::var("SOLANA_SQUARED_LAST_PROOF_SO") {
            assert_eq!(
                sha256_hex(&fs::read(&env_so).unwrap()),
                lp_sha,
                "SOLANA_SQUARED_LAST_PROOF_SO must match emitted last_proof.so"
            );
        }
        (
            sha256_hex(&vault_node_so),
            vault_node_so.len(),
            lp_sha,
            last_proof_so.len(),
            sha256_hex(&last_proof_rows),
            last_proof_rows.len(),
            sha256_hex(&wired_18_plan),
            wired_18_plan.len(),
            sha256_hex(&stake_so),
            sha256_hex(&trampoline_so),
            sha256_hex(&escape_item_so),
        )
    };
    let book_digest = hex::encode(custody_book().book_digest());

    let (out_dir, _tmp_guard): (PathBuf, Option<tempfile::TempDir>) =
        match std::env::var_os("LIVE_BATCH_OUT_DIR") {
            Some(p) => {
                let d = PathBuf::from(p);
                fs::create_dir_all(&d).unwrap();
                (d, None)
            }
            None => {
                let t = tempfile::Builder::new()
                    .prefix("solana-squared-custody-live-")
                    .tempdir()
                    .unwrap();
                let d = t.path().to_path_buf();
                (d, Some(t))
            }
        };
    let net_dir = out_dir.join("net");
    if net_dir.exists() {
        fs::remove_dir_all(&net_dir).unwrap();
    }

    // Wrap `generate_cluster_configs` on a dedicated thread so any Linux CPU-affinity narrowing
    // during keygen cannot be inherited by `localnet_up` child processes (`prover-0` needs all cores).
    let net_dir_kg = net_dir.clone();
    let lpn_kg = last_proof_name_str.clone();
    let made = std::thread::spawn(move || {
        generate_cluster_configs(&KeygenOptions {
            custody: true,
            batch_circuit: Some(circuit),
            pool: false,
            explorer: false,
            relays: Some(0),
            committee_size: 4,
            fault_bound: 1,
            provers: 1,
            ticket_bits: 0,
            tickets: 0,
            max_seqs: 16,
            base_port: free_ports(),
            gpu,
            execution: L1ExecutionKind::in_room(format!("custody:{lpn_kg}")),
            ..KeygenOptions::new(&net_dir_kg)
        })
    })
    .join()
    .unwrap()
    .unwrap();
    let custody_programs = made.manifest.custody.as_ref().expect("custody manifest");
    assert_eq!(
        custody_programs.batch_circuit,
        circuit,
        "manifest must pin the real k=18 custody circuit"
    );
    assert!(
        custody_programs.escape_verifier.is_some(),
        "manifest must pin escape_item.so as frozen-vault escape verifier"
    );
    assert_eq!(
        custody_programs.escape_circuit,
        escape_pins(&made.manifest).unwrap().circuit_id(),
        "manifest must pin escape_item.so's instance-bound escape circuit"
    );
    circuits_named(&made.manifest).expect("custody manifest must name both circuits");

    // Seed Alice and Bob's zero-balance one-time-key custody accounts into genesis_ledger_hex
    // (custody_room::ROOM checks post-quantum one-time signatures natively inside custody_book,
    // without separate claim checkers or tag-14 CreateAccount).
    let alice = Keys::new([0x11; 32]);
    let bob = Keys::new([0x22; 32]);
    let alice_acct = account_of(&alice);
    let bob_acct = account_of(&bob);
    let bob_l1 = [0xbb; 32];
    let bob_l1_pk = Pubkey::new_from_array(bob_l1);
    {
        let mut manifest = made.manifest.clone();
        let mut accounts: Vec<(Root, Account)> = manifest
            .genesis_ledger()
            .unwrap()
            .accounts()
            .map(|(k, a)| (*k, a.clone()))
            .collect();
        accounts.push((alice_acct, account(&alice.vk(), &COMMITMENT)));
        accounts.push((bob_acct, account(&bob.vk(), &COMMITMENT)));
        let registry = vec![
            panzk_zkvm::solana_squared::note_box::note_box_vk(),
            alice.vk(),
            bob.vk(),
        ];
        let genesis = Ledger::genesis_of(accounts, &registry, &[], &[]).unwrap();
        manifest.genesis_ledger_hex = hex::encode(genesis.to_snapshot_bytes());
        assert_eq!(
            manifest.custody.as_ref().unwrap().escape_circuit,
            escape_pins(&manifest).unwrap().circuit_id(),
            "escape_circuit pin must stay valid after updating genesis_ledger_hex"
        );
        circuits_named(&manifest).expect("custody manifest must remain valid after genesis edit");
        manifest.save(&made.network).unwrap();
    }

    // Tune poll_interval_ms + gather_ms (3.5 s so deposit + 2-leg payment + exit share one batch),
    // and keep prover-0 threads unconstrained while lightweight roles take 2 threads.
    for path in made
        .committee
        .iter()
        .chain(&made.provers)
        .chain([&made.sequencer, &made.watchtower, &made.light_client])
    {
        let c = RoleConfig::load(path).unwrap();
        let is_prover = made.provers.contains(path);
        let is_seq = path == &made.sequencer;
        RoleConfig {
            poll_interval_ms: 50,
            gather_ms: if is_seq { 3_500 } else { c.gather_ms },
            threads: if is_prover { None } else { Some(2) },
            gpu: gpu && is_prover,
            ..c
        }
        .save(path)
        .unwrap();
    }

    let bin_path = PathBuf::from(env!("CARGO_BIN_EXE_solana-squared"));
    if gpu {
        // The same prover on a machine whose Vulkan driver cannot be loaded: it ends when it starts and says why. A node that
        // went on to prove on the CPU instead would still be running when the wait ends.
        let no_driver = out_dir.join("no-vulkan-driver.json");
        let said = out_dir.join("prover-without-a-device.log");
        let mut node = std::process::Command::new(&bin_path)
            .args(["node", "--config"])
            .arg(&made.provers[0])
            .env("VK_DRIVER_FILES", &no_driver)
            .env("VK_ICD_FILENAMES", &no_driver)
            .env("LAST_PROOF_ROOM", &lp_dir)
            .stdout(std::process::Stdio::null())
            .stderr(fs::File::create(&said).unwrap())
            .spawn()
            .unwrap();
        let begun = Instant::now();
        let ended = loop {
            if let Some(status) = node.try_wait().unwrap() {
                break status;
            }
            if begun.elapsed() > Duration::from_secs(600) {
                node.kill().unwrap();
                node.wait().unwrap();
                panic!("a prover set to a device it does not have is still running after ten minutes: {}", fs::read_to_string(&said).unwrap());
            }
            std::thread::sleep(Duration::from_millis(200));
        };
        let said = fs::read_to_string(&said).unwrap();
        assert!(!ended.success() && said.contains("opening last-proof GPU"), "a prover without its device ended {ended}, saying:\n{said}");
        eprintln!("a prover without its device refused to start in {:.1} s", begun.elapsed().as_secs_f64());
    }
    let bin_version = String::from_utf8(
        std::process::Command::new(&bin_path)
            .arg("--version")
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();

    let net = localnet_up(&LocalnetOptions {
        program: Some(sbf_dir.join("vault_node.so")),
        binary: Some(bin_path.clone()),
        ..LocalnetOptions::new(&net_dir)
    })
    .unwrap();
    let guard = LiveGuard { net: Some(net) };
    let handle = guard.net.as_ref().unwrap();
    let m = &handle.manifest;
    let l1 = SolanaRpcL1Client::from_manifest(m, Some(&handle.dir.join("keys/payer.key")), None)
        .unwrap();
    let prover0_key = load_solana_keypair(handle.dir.join("keys/prover-0.key")).unwrap();
    let payer_key = load_solana_keypair(handle.dir.join("keys/payer.key")).unwrap();
    let prover0_pk = prover0_key.pubkey();
    let payer_pk = payer_key.pubkey();
    let vault_pk = Pubkey::new_from_array(m.vault_address().unwrap());
    let vault_prog_pk = Pubkey::new_from_array(m.program_id().unwrap());
    let verifier_prog_pk = Pubkey::new_from_array(m.custody.as_ref().unwrap().decider);

    let gateway = m.light_client_url.trim_end_matches('/').to_string();
    let sequencer = m.sequencer_url.trim_end_matches('/').to_string();
    let bearer = format!(
        "Bearer {}",
        RoleConfig::load(handle.dir.join("sequencer.toml"))
            .unwrap()
            .auth_token
            .expect("auth token")
    );
    let inst = m.step_chain().unwrap().instance();

    let status0 = ask("GET", &format!("{sequencer}/status"), None).unwrap();
    assert_eq!(status0["settled_by"], "proof");
    let v0 = l1.observe_vault().unwrap();
    assert_eq!(v0.seq, 0);
    assert!(!v0.frozen);

    let processes_json: Vec<Value> = handle
        .processes
        .iter()
        .map(|p| {
            json!({
                "name": p.name,
                "pid": handle.pid(&p.name),
                "url": p.url,
                "args": p.args,
            })
        })
        .collect();
    eprintln!(
        "Booted {} live processes (vault={}, verifier={}, circuit={}, book={})",
        processes_json.len(),
        vault_pk,
        verifier_prog_pk,
        last_proof_name_str,
        book_digest
    );

    let wait_still = |want_seq: u64| -> u64 {
        let mut ticks = 0u64;
        until("network to settle and catch up", || {
            ticks += 1;
            if ticks % 20 == 0 {
                if let Ok(st) = handle.status() {
                    if let Some(dead) = st.iter().find(|p| !p.alive) {
                        panic!("live process {} exited while waiting for settlement", dead.name);
                    }
                }
            }
            let s = ask("GET", &format!("{sequencer}/status"), None).ok()?;
            let next = num(&s["next_seq"]);
            let l1_snap = l1.observe_vault().ok()?;
            let seen = ask("GET", &format!("{gateway}/state"), None)
                .ok()
                .map(|v| num(&v["batches"]));
            if l1_snap.seq >= want_seq
                && l1_snap.seq == next
                && l1_snap.inbox == l1_snap.deposits_total_count
                && seen == Some(next)
            {
                Some(num(&s["next_slot"]))
            } else {
                None
            }
        })
    };

    let target_seq = num(&status0["next_seq"]);
    let batch_slot = num(&status0["next_slot"]);
    assert_eq!(target_seq, 0, "fresh custody network starts at seq=0");

    // --- Snapshot exact pre-batch L1 state and signatures ---
    let mut pre_sigs: BTreeSet<String> = BTreeSet::new();
    for k in [&vault_pk, &verifier_prog_pk, &prover0_pk, &payer_pk] {
        pre_sigs.extend(list_sigs_newest_first(&l1, k));
    }
    let vault_before = l1.observe_vault().unwrap();
    let prover0_bal_before = l1.balance(&prover0_pk.to_bytes()).unwrap();
    let payer_bal_before = l1.balance(&payer_pk.to_bytes()).unwrap();
    let vault_bal_before = l1.balance(&vault_pk.to_bytes()).unwrap();
    let bob_l1_before = l1.balance(&bob_l1).unwrap();

    // --- Target Custody Batch (`target_seq = 0`): L1 deposit + signed 2-leg payment + L1 exit ---
    let batch_clock = Instant::now();

    // 1. L1 Deposit into Clean vault_node.so (`OP_ENQUEUE`)
    let deposit_cu = l1.deposit(DEPOSIT_LAMPORTS, &wide(&alice_acct), None).unwrap();
    let deposit_done_s = batch_clock.elapsed().as_secs_f64();
    eprintln!("Enqueued L1 deposit of {DEPOSIT_LAMPORTS} lamports for Alice ({deposit_cu} CU)");

    // Wait briefly so sequencer polls L1 and opens Draft::new with Alice's 10M lamport deposit.
    std::thread::sleep(Duration::from_millis(600));

    // 2. Signed 2-leg custody payment (Alice -> Bob, 4_000_000 lamports, both one-time signed)
    let pay_salt: Root = [101, 0xdeadbeef, 0, 0];
    let pay_tx = tx_of(&pay_salt, &[], [alice_acct, bob_acct].into_iter());
    let pay_auth = format!(
        "{},{}",
        sign_leg(&inst, &alice, &pay_tx, &alice_acct, -(PAYMENT_LAMPORTS as i64), 0, batch_slot),
        sign_leg(&inst, &bob, &pay_tx, &bob_acct, PAYMENT_LAMPORTS as i64, 0, batch_slot),
    );
    let pay_action = serde_json::to_value(MempoolAction::TransferOrExit {
        salt: pay_salt,
        from: alice_acct,
        from_new_commitment: COMMITMENT,
        to: Some(bob_acct),
        to_new_commitment: Some(COMMITMENT),
        to_new_vk: None,
        exit_recipient_hex: None,
        lamports: PAYMENT_LAMPORTS,
        asset: NATIVE,
        token_amount: 0,
        fee: 0,
        auth_hex: pay_auth,
        signer_pubkey_hex: None,
    })
    .unwrap();

    // 3. L1 withdrawal/exit (Bob -> bob_l1, 1_500_000 lamports, one-time signed by Bob at nonce=1)
    let exit_salt: Root = [102, 0xdeadbeef, 0, 0];
    let exit_tx = tx_of(
        &exit_salt,
        &[Crossing::value(key_of(&bob_l1), EXIT_LAMPORTS)],
        std::iter::once(bob_acct),
    );
    let exit_auth = sign_leg(
        &inst,
        &bob,
        &exit_tx,
        &bob_acct,
        -(EXIT_LAMPORTS as i64),
        1,
        batch_slot,
    );
    let exit_action = serde_json::to_value(MempoolAction::TransferOrExit {
        salt: exit_salt,
        from: bob_acct,
        from_new_commitment: COMMITMENT,
        to: None,
        to_new_commitment: None,
        to_new_vk: None,
        exit_recipient_hex: Some(hex::encode(bob_l1)),
        lamports: EXIT_LAMPORTS,
        asset: NATIVE,
        token_amount: 0,
        fee: 0,
        auth_hex: exit_auth,
        signer_pubkey_hex: None,
    })
    .unwrap();

    let gw1 = gateway.clone();
    let gw2 = gateway.clone();
    let h_pay = std::thread::spawn(move || ask("POST", &format!("{gw1}/submit"), Some(&pay_action)));
    std::thread::sleep(Duration::from_millis(400));
    let h_exit = std::thread::spawn(move || ask("POST", &format!("{gw2}/submit"), Some(&exit_action)));

    let pay_resp = h_pay.join().unwrap().expect("2-leg custody payment accepted");
    let exit_resp = h_exit.join().unwrap().expect("L1 exit accepted");
    let pay_seq = num(&pay_resp["seq"]);
    let exit_seq = num(&exit_resp["seq"]);
    let certified_s = batch_clock.elapsed().as_secs_f64();
    eprintln!(
        "Batch certified at {certified_s:.2}s (pay_seq={pay_seq}, exit_seq={exit_seq}, target_seq={target_seq})"
    );
    assert_eq!(pay_seq, target_seq, "payment must land in target custody batch");
    assert_eq!(exit_seq, target_seq, "exit must land in the same target custody batch");

    // Wait for prover-0 to prove k=18 LastProof, stage via 3,600B v1 writes, verify in 2 cranks,
    // settle vault_node.so, and close both staging buffer & receipt.
    wait_still(target_seq + 1);
    // Wait until CLOSE_RECEIPT (op=2) by prover-0 has also landed after OP_SETTLE.
    until("prover-0 CLOSE_RECEIPT to land after OP_SETTLE", || {
        let sigs = list_sigs_newest_first(&l1, &prover0_pk);
        let newest = sigs.first()?;
        if pre_sigs.contains(newest) {
            return None;
        }
        let tx_b64 = l1
            .rpc
            .call("getTransaction", json!([newest, { "encoding": "base64", "maxSupportedTransactionVersion": 1 }]))
            .ok()?;
        let raw = BASE64.decode(tx_b64["transaction"][0].as_str()?).ok()?;
        let dec = decode_transaction(&raw).ok()?;
        let keys = dec.message.static_account_keys();
        dec.message
            .instructions()
            .iter()
            .any(|ix| keys[ix.program_id_index as usize] == verifier_prog_pk && ix.data.first() == Some(&2))
            .then_some(())
    });
    let settled_s = batch_clock.elapsed().as_secs_f64();

    let vault_after_settle = l1.observe_vault().unwrap();
    let prover0_bal_after = l1.balance(&prover0_pk.to_bytes()).unwrap();
    assert_eq!(vault_after_settle.seq, target_seq + 1);
    assert_eq!(vault_after_settle.inbox, vault_before.inbox + 1);
    assert!(!vault_after_settle.frozen);
    assert_ne!(vault_after_settle.state, vault_before.state);

    // Verify Alice & Bob post-batch states via light client proofs.
    let (_, alice_nonce, alice_bal) = shown_account(m, &bearer, &gateway, &alice_acct, &vault_after_settle);
    let (_, bob_nonce, bob_bal) = shown_account(m, &bearer, &gateway, &bob_acct, &vault_after_settle);
    assert_eq!((alice_nonce, alice_bal), (1, DEPOSIT_LAMPORTS - PAYMENT_LAMPORTS));
    assert_eq!((bob_nonce, bob_bal), (2, PAYMENT_LAMPORTS - EXIT_LAMPORTS));

    // Verify served batch flows (1 deposit, 1 exit).
    let (batch_header, _, _, batch_data) = served_batch(m, &bearer, target_seq);
    let (batch_deposits, batch_exits) = flows_of(&batch_data).unwrap();
    assert_eq!(batch_deposits.len(), 1);
    assert_eq!(batch_exits.len(), 1);
    assert_eq!(batch_exits[0].recipient, bob_l1);
    assert_eq!(batch_exits[0].amount, EXIT_LAMPORTS);

    // 4. Claim Bob's exit on L1 (`OP_CLAIM_EXIT` on `vault_node.so`)
    let settled = l1
        .settled_with(target_seq, |n| {
            let (h, _, _, d) = served_batch(m, &bearer, n);
            Ok((h, flows_of(&d).unwrap().1))
        })
        .unwrap()
        .expect("settled batch payout");
    let claim_idx = settled
        .own
        .clone()
        .find(|&i| settled.exits[i].recipient == bob_l1 && settled.exits[i].amount == EXIT_LAMPORTS)
        .expect("bob exit in settled outbox");
    let claim_cu = l1
        .execute_action(&L1Action::ClaimExit {
            first: settled.first,
            index: claim_idx,
            exits: settled.exits.clone(),
        })
        .unwrap();
    let total_s = batch_clock.elapsed().as_secs_f64();
    let bob_l1_after = l1.balance(&bob_l1).unwrap();
    let payer_bal_after = l1.balance(&payer_pk.to_bytes()).unwrap();
    let vault_bal_after = l1.balance(&vault_pk.to_bytes()).unwrap();
    assert_eq!(
        bob_l1_after,
        bob_l1_before + EXIT_LAMPORTS,
        "Bob must receive exact L1 exit payout"
    );
    eprintln!(
        "Settled at {settled_s:.2}s, claimed exit at {total_s:.2}s (claim_cu={claim_cu}, bob_l1 += {EXIT_LAMPORTS})"
    );

    // --- Collect EVERY transaction of target_seq in exact chronological execution order ---
    // Clean v3.1 OP_SETTLE (paid by prover-0) touches payer_pk via atomic OP_CLOSE_CONSUMED_INBOX,
    // and OP_CLAIM_EXIT (paid by payer_pk) touches prover0_pk via BatchOutbox rent refund to opener.
    // Partition strictly by each transaction's actual fee payer (`static_account_keys()[0]`).
    let tx_fee_payer = |sig: &str| -> Pubkey {
        let tx_b64 = l1
            .rpc
            .call("getTransaction", json!([sig, { "encoding": "base64", "maxSupportedTransactionVersion": 1 }]))
            .unwrap();
        let raw = BASE64.decode(tx_b64["transaction"][0].as_str().unwrap()).unwrap();
        let decoded = decode_transaction(&raw).unwrap();
        decoded.message.static_account_keys()[0]
    };
    let mut payer_new: Vec<String> = list_sigs_newest_first(&l1, &payer_pk)
        .into_iter()
        .filter(|s| !pre_sigs.contains(s) && tx_fee_payer(s) == payer_pk)
        .collect();
    payer_new.reverse();
    let mut prover_new: Vec<String> = list_sigs_newest_first(&l1, &prover0_pk)
        .into_iter()
        .filter(|s| !pre_sigs.contains(s) && tx_fee_payer(s) == prover0_pk)
        .collect();
    prover_new.reverse();

    assert_eq!(payer_new.len(), 2, "expected exact [OP_ENQUEUE, OP_CLAIM_EXIT] paid by payer, got {payer_new:?}");
    let mut ordered_sigs = Vec::with_capacity(prover_new.len() + 2);
    ordered_sigs.push(payer_new[0].clone()); // OP_ENQUEUE
    ordered_sigs.extend(prover_new.iter().cloned()); // STAGE_OPEN, STAGE_WRITE*, CRANK_1, CRANK_2, STAGE_CLOSE, OP_SETTLE+CLOSE_CONSUMED, CLOSE_RECEIPT
    ordered_sigs.push(payer_new[1].clone()); // OP_CLAIM_EXIT

    // Verify zero duplicates and that we didn't miss any transaction touching vault or verifier.
    let ordered_set: BTreeSet<String> = ordered_sigs.iter().cloned().collect();
    assert_eq!(ordered_set.len(), ordered_sigs.len(), "duplicate signature in ordered_sigs");
    for k in [&vault_pk, &verifier_prog_pk] {
        for s in list_sigs_newest_first(&l1, k) {
            if !pre_sigs.contains(&s) {
                assert!(ordered_set.contains(&s), "missed transaction {s} on {k}");
            }
        }
    }

    // Now verify double-claim is refused (after snapshotting happy-path signatures).
    assert!(
        l1.execute_action(&L1Action::ClaimExit {
            first: settled.first,
            index: claim_idx,
            exits: settled.exits,
        })
        .is_err(),
        "double exit claim must be rejected"
    );

    // Query raw getTransaction (both json and base64) for every single transaction.
    let vault_prog_str = vault_prog_pk.to_string();
    let verifier_prog_str = verifier_prog_pk.to_string();
    let vault_acct_str = vault_pk.to_string();
    let bob_l1_str = bob_l1_pk.to_string();
    let payer_str = payer_pk.to_string();

    let mut rows = Vec::with_capacity(ordered_sigs.len());
    let mut jsonl_lines = Vec::with_capacity(ordered_sigs.len());
    for (idx, sig) in ordered_sigs.iter().enumerate() {
        let tx_json = l1
            .rpc
            .call("getTransaction", json!([sig, { "encoding": "json", "maxSupportedTransactionVersion": 1 }]))
            .unwrap();
        let tx_b64 = l1
            .rpc
            .call("getTransaction", json!([sig, { "encoding": "base64", "maxSupportedTransactionVersion": 1 }]))
            .unwrap();
        let (rec, raw_entry) = classify_tx(
            idx + 1,
            sig,
            &tx_json,
            &tx_b64,
            &vault_prog_str,
            &verifier_prog_str,
            &vault_acct_str,
            &bob_l1_str,
            &payer_str,
        );
        jsonl_lines.push(serde_json::to_string(&raw_entry).unwrap());
        rows.push(rec);
    }

    // Validate exact structure of the settlement pipeline.
    let stage_opens: Vec<_> = rows.iter().filter(|r| r.opcode == Some(250) && r.program_id == verifier_prog_str).collect();
    let mut stage_writes: Vec<_> = rows.iter().filter(|r| r.opcode == Some(251) && r.program_id == verifier_prog_str).collect();
    let stage_closes: Vec<_> = rows.iter().filter(|r| r.opcode == Some(252) && r.program_id == verifier_prog_str).collect();
    let cranks: Vec<_> = rows.iter().filter(|r| r.category == "verify").collect();
    let settles: Vec<_> = rows.iter().filter(|r| r.category == "settle").collect();
    let receipt_closes: Vec<_> = rows.iter().filter(|r| r.opcode == Some(2) && r.program_id == verifier_prog_str).collect();
    assert_eq!(stage_opens.len(), 1, "expected 1 STAGE_OPEN");
    const CHUNK: usize = 3_600;
    let proof_bytes = stage_opens[0].stage_size.expect("allocation in STAGE_OPEN")
        .checked_sub(dsig_solana_wire::semvm::last_proof::P_STATEMENT).unwrap();
    assert!(proof_bytes > 0);
    assert_eq!(stage_writes.len(), proof_bytes.div_ceil(CHUNK));
    stage_writes.sort_unstable_by_key(|r| r.write_offset);
    for (i, r) in stage_writes.iter().enumerate() {
        assert_eq!(r.write_offset, Some(i * CHUNK));
        assert_eq!(r.payload_bytes, CHUNK.min(proof_bytes - i * CHUNK));
        assert!(r.wire_bytes <= 4_096);
        if r.tx_version != "v1" {
            assert!(r.payload_bytes < CHUNK && r.wire_bytes <= 1_232, "only a short tail can use a legacy packet");
        }
    }
    assert_eq!(stage_closes.len(), 1, "expected 1 STAGE_CLOSE");
    assert_eq!(cranks.len(), 2, "expected exact 2 verifier cranks on two-call plan18");
    assert_eq!(settles.len(), 1, "expected 1 Clean vault OP_SETTLE");
    assert_eq!(receipt_closes.len(), 1, "expected 1 CLOSE_RECEIPT");

    // Recompute every subtotal strictly from the chain-recorded rows.
    let sum_subset = |pred: &dyn Fn(&ClassifiedTx) -> bool| -> Value {
        let matched: Vec<_> = rows.iter().filter(|r| pred(r)).collect();
        let cu: u64 = matched.iter().map(|r| r.compute_units_consumed).sum();
        let prog_cu: u64 = matched.iter().filter_map(|r| r.program_cu).sum();
        let wire: usize = matched.iter().map(|r| r.wire_bytes).sum();
        let payload: usize = matched.iter().map(|r| r.payload_bytes).sum();
        let fees: u64 = matched.iter().map(|r| r.fee_lamports).sum();
        let rent: i128 = matched.iter().map(|r| r.rent_delta_lamports).sum();
        json!({
            "tx_count": matched.len(),
            "compute_units_consumed": cu,
            "program_cu_sum": prog_cu,
            "wire_bytes": wire,
            "payload_bytes": payload,
            "fee_lamports": fees,
            "net_rent_delta_lamports": rent,
            "net_lamports_cost": i128::from(fees) + rent,
        })
    };

    let verify_and_settle = sum_subset(&|r| r.category == "verify" || r.category == "settle");
    let staging_and_closes = sum_subset(&|r| r.category == "staging" || r.category == "close");
    let all_in_settlement = sum_subset(&|r| matches!(r.category.as_str(), "staging" | "verify" | "settle" | "close"));
    let full_lifecycle = sum_subset(&|_| true);

    // Exact single-lamport reconciliation against prover-0's chain balance before/after!
    let prover0_spent = i128::from(prover0_bal_before) - i128::from(prover0_bal_after);
    assert_eq!(
        prover0_spent,
        all_in_settlement["net_lamports_cost"].as_i64().unwrap() as i128,
        "prover-0 exact balance delta must match all_in_settlement fees + rent delta"
    );
    let payer_spent = i128::from(payer_bal_before) - i128::from(payer_bal_after);
    let deposit_and_claim = sum_subset(&|r| r.category == "deposit" || r.category == "claim");
    let deposit_row = rows.iter().find(|r| r.category == "deposit").expect("deposit row");
    let settle_row = rows.iter().find(|r| r.category == "settle").expect("settle row");
    assert_eq!(
        settle_row.user_payer_refund_lamports,
        deposit_row.rent_delta_lamports,
        "atomic OP_CLOSE_CONSUMED_INBOX inside OP_SETTLE must refund the exact inbox PDA rent to payer"
    );
    assert_eq!(
        payer_spent,
        deposit_and_claim["net_lamports_cost"].as_i64().unwrap() as i128
            + i128::from(DEPOSIT_LAMPORTS)
            - settle_row.user_payer_refund_lamports,
        "payer exact balance delta must match deposit principal + deposit/claim fees (net inbox rent = 0)"
    );

    assert_eq!(proof_bytes, stage_writes.iter().map(|r| r.payload_bytes).sum::<usize>());
    let git_commit = std::env::var("LIVE_BATCH_COMMIT").ok().unwrap_or_else(|| {
        std::process::Command::new("git")
            .args(["rev-parse", "HEAD"])
            .output()
            .ok()
            .and_then(|o| String::from_utf8(o.stdout).ok())
            .map(|s| s.trim().to_string())
            .unwrap_or_default()
    });
    let overlay_note = std::env::var("LIVE_BATCH_OVERLAY").unwrap_or_else(|_| "none".to_string());

    // Parse prover-0 log for any proving duration lines.
    let prover_log = fs::read_to_string(handle.dir.join("logs/prover-0.log")).unwrap_or_default();
    if gpu {
        assert!(
            prover_log.contains("[last-proof] Vulkan GPU device opened:"),
            "the prover set to the GPU opened no device; its log:\n{prover_log}"
        );
    }
    let prover_log_lines: Vec<String> = prover_log.lines().map(ToString::to_string).collect();

    // Summarize counts by opcode/label.
    let mut by_label: BTreeMap<String, (usize, u64, usize, u64, i128)> = BTreeMap::new();
    for r in &rows {
        let e = by_label.entry(r.label.clone()).or_default();
        e.0 += 1;
        e.1 += r.compute_units_consumed;
        e.2 += r.wire_bytes;
        e.3 += r.fee_lamports;
        e.4 += r.rent_delta_lamports;
    }

    let test_name = if gpu { "live_multiprocess_custody_batch_settles_with_vulkan_last_proof" } else { "live_multiprocess_custody_batch_settles_with_last_proof" };
    let repro_cmd = format!(
        "SOLANA_SQUARED_BATCH_CIRCUIT=$(cat dsig-v2/crates/dsig-lastproof/artifacts/last_proof.name) \
SOLANA_SQUARED_LAST_PROOF_SO=$PWD/dsig-v2/crates/dsig-lastproof/artifacts/last_proof.so \
LAST_PROOF_ROOM=$PWD/dsig-v2/crates/dsig-lastproof/artifacts \
DSIG_PIN=0 \
cargo test --profile measure --locked -p solana-squared-node{} \
--test custody_live_batch {} -- --exact --ignored --nocapture",
        if gpu { " --features vulkan" } else { "" },
        test_name,
    );

    let tx_rows_json: Vec<Value> = rows
        .iter()
        .map(|r| {
            json!({
                "index": r.index,
                "category": r.category,
                "label": r.label,
                "program_id": r.program_id,
                "opcode": r.opcode,
                "tx_version": r.tx_version,
                "signature": r.signature,
                "slot": r.slot,
                "wire_bytes": r.wire_bytes,
                "payload_bytes": r.payload_bytes,
                "compute_units_consumed": r.compute_units_consumed,
                "program_cu": r.program_cu,
                "fee_lamports": r.fee_lamports,
                "fee_payer": r.fee_payer,
                "fee_payer_balance_delta": r.fee_payer_balance_delta,
                "rent_delta_lamports": r.rent_delta_lamports,
                "principal_transfer_lamports": r.principal_transfer_lamports,
            })
        })
        .collect();

    let receipt = json!({
        "chain": {
            "kind": "LiteSVM JSON-RPC server (solana-squared l1-server process)",
            "litesvm_crate_version": "0.18.3",
            "solana_squared_version": bin_version,
            "v1_packet_limit_bytes": 4096,
        },
        "provenance": {
            "origin_main_commit": git_commit,
            "overlay": overlay_note,
            "reproduction_command": repro_cmd,
            "test_name": format!("custody_live_batch::{test_name}"),
        },
        "artifacts": {
            "custody_book_digest": book_digest,
            "last_proof_name": last_proof_name_str,
            "k": 18,
            "proof_bytes_with_statement": proof_bytes,
            "stage_write_chunk_bytes": 3600,
            "sha256": {
                "vault_node.so": vault_node_sha,
                "last_proof.so": last_proof_sha,
                "last_proof.rows": last_proof_rows_sha,
                "wired-18.plan": wired_18_plan_sha,
                "stake.so": stake_sha,
                "trampoline.so": trampoline_sha,
                "escape_item.so": escape_item_sha,
            },
            "sizes_bytes": {
                "vault_node.so": vault_node_len,
                "last_proof.so": last_proof_len,
                "last_proof.rows": last_proof_rows_len,
                "wired-18.plan": wired_18_plan_len,
            },
        },
        "network": {
            "process_count": processes_json.len(),
            "processes": processes_json,
            "vault_address": vault_acct_str,
            "vault_program_id": vault_prog_str,
            "verifier_program_id": verifier_prog_str,
            "prover_0_payer": prover0_pk.to_string(),
            "user_payer": payer_pk.to_string(),
            "network_dir": handle.dir.display().to_string(),
            "raw_transactions_jsonl": out_dir.join("live-batch-transactions.jsonl").display().to_string(),
        },
        "batch": {
            "seq": target_seq,
            "settlement_mode": "committee_approved_3_of_4_step_keys",
            "forced_after_window": false,
            "deposits_count": batch_deposits.len(),
            "transactions_count": 2,
            "exits_count": batch_exits.len(),
            "deposit_lamports": DEPOSIT_LAMPORTS,
            "payment_lamports": PAYMENT_LAMPORTS,
            "exit_lamports": EXIT_LAMPORTS,
            "pre_root": hex::encode(vault_before.state),
            "post_root": hex::encode(vault_after_settle.state),
            "header_post_state": hex::encode(batch_header.post_state),
            "inbox_before": vault_before.inbox,
            "inbox_after": vault_after_settle.inbox,
            "vault_balance_before": vault_bal_before,
            "vault_balance_after": vault_bal_after,
            "bob_l1_before": bob_l1_before,
            "bob_l1_after": bob_l1_after,
            "prover_0_balance_before": prover0_bal_before,
            "prover_0_balance_after": prover0_bal_after,
            "prover_0_net_spent_lamports": prover0_spent,
        },
        "timings_seconds": {
            "deposit_enqueue_s": deposit_done_s,
            "batch_certified_s": certified_s,
            "l1_settled_and_closed_s": settled_s,
            "prove_and_settle_s": settled_s - certified_s,
            "full_lifecycle_through_exit_claim_s": total_s,
        },
        "totals": {
            "verification_and_settle": verify_and_settle,
            "staging_and_closes": staging_and_closes,
            "all_in_batch_settlement": all_in_settlement,
            "deposit_and_exit_claim": deposit_and_claim,
            "full_custody_lifecycle": full_lifecycle,
        },
        "transactions": tx_rows_json,
        "prover_0_log_tail": &prover_log_lines[prover_log_lines.len().saturating_sub(30)..],
    });

    // Write raw JSONL, structured JSON receipt, and Markdown receipt.
    fs::write(
        out_dir.join("live-batch-transactions.jsonl"),
        jsonl_lines.join("\n") + "\n",
    )
    .unwrap();
    fs::write(
        out_dir.join("live-batch-receipt.json"),
        serde_json::to_string_pretty(&receipt).unwrap() + "\n",
    )
    .unwrap();

    let mut md = String::new();
    md.push_str("# Live Multi-Process Custody Batch Settlement Receipt (`LastProof` k=18 + Cut 1 v1 Direct Staging)\n\n");
    md.push_str(&format!(
        "- **Chain**: LiteSVM JSON-RPC server (`solana-squared l1-server` process, `litesvm 0.18.3`, 4,096 B v1 packets)\n\
         - **Commit (`origin/main`)**: `{git_commit}` (overlay: `{overlay_note}`)\n\
         - **Binary**: `{bin_version}`\n\
         - **Settlement mode**: Live 4-seat committee (`3-of-4` one-time step-key approval verified inside `k = 18` `LastProof`; NOT forced, NOT 4-row demo, NOT committee fastpath)\n\
         - **Custody batch `seq = {target_seq}` contents**: `1` L1 deposit (`{DEPOSIT_LAMPORTS}` lamports), `2` L2 transactions (`1` signed 2-leg custody payment Alice→Bob of `{PAYMENT_LAMPORTS}` lamports + `1` signed L1 withdrawal/exit Bob→L1 of `{EXIT_LAMPORTS}` lamports), `1` L1 exit claimed (`OP_CLAIM_EXIT`)\n\
         - **Custody book digest**: `{book_digest}`\n\
         - **Circuit name (`last_proof.name`)**: `{last_proof_name_str}` (`k = 18`, proof + 312 B statement = `{proof_bytes}` bytes)\n\
         - **Program SHA-256**:\n\
           - `vault_node.so`: `{}` ({} B)\n\
           - `last_proof.so`: `{}` ({} B)\n\
           - `stake.so`: `{}`\n\
           - `trampoline.so`: `{}`\n\
           - `escape_item.so`: `{}`\n\
         - **Raw `getTransaction` dump**: `live-batch-transactions.jsonl` ({} transactions, every tx includes `preBalances`, `postBalances`, `fee`, `computeUnitsConsumed`, `logMessages`, `txBase64`)\n\n",
        vault_node_sha,
        vault_node_len,
        last_proof_sha,
        last_proof_len,
        stake_sha,
        trampoline_sha,
        escape_item_sha,
        rows.len(),
    ));

    md.push_str("## Summary Totals (Recomputed Strictly from Chain-Recorded `getTransaction`)\n\n");
    md.push_str("| Slice | Txs | Compute Units | Wire Bytes | Fee (lamports) | Net Rent Delta (lamports) | Net Cost (lamports) |\n");
    md.push_str("|---|---:|---:|---:|---:|---:|---:|\n");
    for (name, v) in [
        ("**Verification + Settle (2 cranks + 1 Clean vault `OP_SETTLE`)**", &verify_and_settle),
        ("Staging + Closes (`open=250`, `3,600 B` v1 `write=251`, `close=252`, `close_receipt=2`)", &staging_and_closes),
        ("**All-in Batch Settlement (Staging + Verify + Settle + Closes)**", &all_in_settlement),
        ("User L1 Deposit + Exit Claim (`OP_ENQUEUE` + `OP_CLAIM_EXIT`)", &deposit_and_claim),
        ("**Full Custody Lifecycle (Deposit + Settlement + Exit Claim)**", &full_lifecycle),
    ] {
        md.push_str(&format!(
            "| {name} | {} | {} | {} | {} | {} | {} |\n",
            v["tx_count"],
            v["compute_units_consumed"],
            v["wire_bytes"],
            v["fee_lamports"],
            v["net_rent_delta_lamports"],
            v["net_lamports_cost"],
        ));
    }
    md.push_str(&format!(
        "\n- **Wall-clock**: batch certified at `{certified_s:.2}s`, proved + staged + settled + closed at `{settled_s:.2}s` (`prove + settle = {:.2}s`), exit claimed at `{total_s:.2}s`.\n\
         - **Exact `prover-0` balance reconciliation**: `{prover0_bal_before} - {prover0_bal_after} = {prover0_spent}` lamports (`fees + outbox_rent`; staging buffer and receipt rent net to `0`).\n\n",
        settled_s - certified_s
    ));

    md.push_str("## Every Solana Transaction in Execution Order\n\n");
    md.push_str("| # | Category | Instruction / Opcode | Ver | Slot | Wire B | Payload B | Compute Units | Fee (lamports) | Rent Delta (lamports) | Signature |\n");
    md.push_str("|---:|---|---|---|---:|---:|---:|---:|---:|---:|---|\n");
    for r in &rows {
        md.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | `{}` |\n",
            r.index,
            r.category,
            r.label,
            r.tx_version,
            r.slot,
            r.wire_bytes,
            r.payload_bytes,
            r.compute_units_consumed,
            r.fee_lamports,
            r.rent_delta_lamports,
            r.signature,
        ));
    }

    md.push_str("\n## Reproduction Command\n\n```sh\n");
    md.push_str(&repro_cmd);
    md.push_str("\n```\n");

    fs::write(out_dir.join("live-batch-receipt.md"), &md).unwrap();
    eprintln!(
        "Live custody batch totals: verify_and_settle={} all_in_settlement={} full_lifecycle={}",
        verify_and_settle, all_in_settlement, full_lifecycle
    );
    eprintln!(
        "Wrote live-batch-receipt.{{json,md}} and live-batch-transactions.jsonl to {}",
        out_dir.display()
    );
}

#[path = "custody_live_batch/backlog.rs"]
mod backlog;
