//! Real managed R1 on one private D12 ledger. The funding controller
//! survives. It must recover the paid prefix before tendering the suffix.
#![cfg(unix)]

#[path = "r1_support/receipt.rs"]
mod receipt;

use dreggference_sdk::dreggfi_router::local_market::LocalMarket;
use dreggference_wire::{receipt::sha256, tab_voucher::TabTickFrame};
use serde_json::{json, Value};
use std::{
    env,
    fs::{self, File, Permissions},
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

type Pin = [u8; 32];
const QUOTE: Pin = [9; 32];

fn path(name: &str) -> PathBuf {
    PathBuf::from(env::var_os(name).unwrap_or_else(|| panic!("set {name}")))
        .canonicalize()
        .unwrap()
}

#[derive(Clone, Copy)]
enum Cut {
    BeforeIssue(u8),
    AfterSync,
    AfterProjection(u8),
}

fn buy(order: &Path, ids: Option<&Path>, cut: Cut) -> Output {
    command(order, ids, cut).output().unwrap()
}

fn command(order: &Path, ids: Option<&Path>, cut: Cut) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_market-node"));
    cmd.arg("buy-encrypted")
        .arg(order)
        .env_remove("DREGG_NATIVE_R1")
        .env_remove("DREGG_R1_CUT_BEFORE_ISSUE")
        .env_remove("DREGG_R1_CUT_AFTER_SYNC")
        .env_remove("DREGG_R1_CUT_AFTER_PROJECTION")
        .env("DREGG_AUCTION_TIER", "Everyday80")
        .env("DREGG_COMPACT_ORDER", "0")
        .env("DREGG_SUFFIX_SLOTS", "3,1")
        .env("AUDIT_PROJECTIONS", "1")
        .env_remove("DREGG_OPERATOR_WALLET")
        .env_remove("DREGG_WALLET_ROSTER")
        .env_remove("DREGG_TENDER_DIR")
        .stdin(Stdio::null());
    match cut {
        Cut::BeforeIssue(i) => cmd.env("DREGG_R1_CUT_BEFORE_ISSUE", i.to_string()),
        Cut::AfterSync => cmd.env("DREGG_R1_CUT_AFTER_SYNC", "1"),
        Cut::AfterProjection(n) => cmd.env("DREGG_R1_CUT_AFTER_PROJECTION", n.to_string()),
    };
    for name in [
        "PRIVATE_BUYER",
        "PRIVATE_PURCHASE",
        "EARNED_EXIT",
        "DPW_LIVE_WORKER_BIN",
        "PRIVATE_SKETCH_DIR",
        "DREGG_BONSAI_2B_GGUF",
    ] {
        cmd.env(name, path(name));
    }
    if let Some(file) = ids {
        cmd.arg("--ids").arg(file);
    }
    cmd
}

fn success(result: &Output) {
    assert!(
        result.status.success(),
        "{}: {}",
        result.status,
        String::from_utf8_lossy(&result.stderr)
    );
}

// Reopen the actual SDK ledger independently of the CLI's price summary.
// One funding checkpoint precedes one terminal per operator. Any extra
// transition, even one which leaves the aggregate vault unchanged, fails.
fn inspect(order: &Path) -> [Pin; 2] {
    let ledger = LocalMarket::open(&order.join("market")).unwrap();
    let mut previous = None;
    let mut terminals = [[0; 32]; 2];
    let mut vault = 250;
    for (index, (job, worker, ticks)) in [("initial", 43, 1), ("replacement", 45, 3)]
        .into_iter()
        .enumerate()
    {
        let dir = order.join(job);
        let state = fs::read(dir.join("state")).unwrap();
        assert_eq!(&state[..2], &[worker, ticks]);
        let leaf: Pin = state[2..34].try_into().unwrap();
        let pin: [u8; 72] = fs::read(dir.join("pin")).unwrap().try_into().unwrap();
        let funded: Pin = pin[..32].try_into().unwrap();
        let nf: Pin = pin[32..64].try_into().unwrap();
        let due = u64::from_le_bytes(pin[64..].try_into().unwrap());
        assert_eq!(due, u64::from(ticks) * 2);
        assert_eq!(ledger.predecessor(funded).unwrap(), previous);
        let before = ledger.snapshot(funded).unwrap();
        assert_eq!(before.vault_balance(&QUOTE), vault);
        assert!(!before.is_nullifier_spent(&nf));
        let position = before.tree().len().checked_sub(3).unwrap();
        assert_eq!(before.leaf_commitment(position.into()), Some(leaf));

        let wire = fs::read(dir.join("buyer/authorized")).unwrap();
        assert!(wire == fs::read(dir.join("worker/earned")).unwrap());
        let frame = TabTickFrame::from_wire_bytes(&wire).unwrap();
        assert_eq!(frame.tick, u32::from(ticks));
        let spent = ledger.first_spend(nf).unwrap().unwrap();
        assert_eq!(ledger.predecessor(spent).unwrap(), Some(funded));
        let after = ledger.snapshot(spent).unwrap();
        assert!(after.is_nullifier_spent(&nf));
        vault -= due;
        assert_eq!(after.vault_balance(&QUOTE), vault);
        let expected = sha256(&[b"private-order/settled/v1", &spent, &pin, &state, &wire]);
        assert_eq!(fs::read(dir.join("settled.pin")).unwrap(), expected);
        terminals[index] = spent;
        previous = Some(spent);
    }
    assert_eq!(vault, 242);
    assert_eq!(ledger.pin(), previous);
    terminals
}

#[test]
#[ignore = "requires private pinned 2B, Vulkan worker and four native executables"]
fn native_r1() {
    replacement(Cut::BeforeIssue(1));
}

#[test]
#[ignore = "requires private pinned 2B, Vulkan worker and four native executables"]
fn native_r1_synced_voucher() {
    replacement(Cut::AfterSync);
}

#[test]
#[ignore = "requires private pinned 2B, Vulkan worker and four native executables"]
fn native_r1_partial_second_group() {
    replacement(Cut::AfterProjection(30));
}

#[test]
#[ignore = "requires private pinned 2B, Vulkan worker and four native executables"]
fn native_r1_partial_first_group() {
    use std::io::{BufRead, BufReader};
    let tmp = tempfile::tempdir().unwrap();
    let order = tmp.path().join("order");
    fs::set_permissions(tmp.path(), Permissions::from_mode(0o700)).unwrap();
    let ids = tmp.path().join("input.json");
    fs::write(&ids, "[760,6511,314,9338,369]").unwrap();
    let mut node = command(&order, Some(&ids), Cut::AfterProjection(23))
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut cut = false;
    let mut waiting = false;
    for line in BufReader::new(node.stderr.take().unwrap()).lines() {
        let line = line.unwrap();
        cut |= line.contains("R1 fault injection DREGG_R1_CUT_AFTER_PROJECTION=23");
        if line.contains("R1 owner waiting for local expiry") {
            waiting = true;
            break;
        }
    }
    // The funding controller has already exited. Kill even the supervising
    // market process as soon as it starts the automatic wait.
    if waiting {
        node.kill().unwrap();
    }
    let status = node.wait().unwrap();
    assert!(
        cut && waiting && !status.success(),
        "expected stopped order, got {status}"
    );
    let initial = order.join("initial");
    let buyer = initial.join("buyer");
    let root = order.join("market");
    assert!(!buyer.join("authorized").exists());
    assert!(!initial.join("worker/earned").exists());
    assert!(!order.join("replacement").exists());
    fs::rename(initial.join("worker"), tmp.path().join("offline")).unwrap();
    let pin: [u8; 64] = fs::read(initial.join("pin")).unwrap().try_into().unwrap();
    let funded: Pin = pin[..32].try_into().unwrap();
    let nf: Pin = pin[32..].try_into().unwrap();
    let reopen = |owner: &str| {
        Command::new(env!("CARGO_BIN_EXE_market-node"))
            .env_clear()
            .env("DREGG_LOCAL_BUYER", owner)
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .args(["buy-encrypted"])
            .arg(&order)
            .output()
            .unwrap()
    };
    let wrong = reopen("44");
    assert_eq!(wrong.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("wrong R1 owner"));
    let ledger = LocalMarket::open(&root).unwrap();
    assert_eq!(ledger.pin(), Some(funded));
    assert_eq!(ledger.first_spend(nf).unwrap(), None);
    assert!(!buyer.join("timeout-claim.bin").exists());
    let before = ledger.snapshot(funded).unwrap();
    drop(ledger);
    let out = reopen("42");
    assert_eq!(
        out.status.code(),
        Some(76),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["settlement"], "local_timeout_refunded");
    let bill = &report["accounting"]["buyer"];
    assert_eq!(bill["paid"], 0);
    assert_eq!(bill["refunded"], 10);
    assert_eq!(bill["change"], 130);
    assert_eq!(bill["remaining"], 140);
    let ledger = LocalMarket::open(&root).unwrap();
    let terminal = ledger.first_spend(nf).unwrap().unwrap();
    assert_eq!(ledger.predecessor(terminal).unwrap(), Some(funded));
    assert_eq!(ledger.pin(), Some(terminal));
    let after = ledger.pool().unwrap();
    assert_eq!(after.tree().len(), before.tree().len() + 1);
    assert_eq!(after.vault_balance(&QUOTE), before.vault_balance(&QUOTE));
    assert_eq!(
        after.spent_nullifier_count(),
        before.spent_nullifier_count() + 1
    );
    drop(ledger);
    // Lose even the local settlement reply. Read the unique ordered
    // spend and decrypt the same output again, without a second proof.
    fs::rename(buyer.join("refunded.bin"), tmp.path().join("lost")).unwrap();
    let report = receipt::inspect(&order);
    assert_eq!(report["status"], "refunded");
    assert_eq!(report["remaining"], 140);
    assert_eq!(report["after"], 250);
    assert_eq!(
        report["legs"],
        json!([
            {"worker":43, "ticks":0, "capacity":5, "paid":0, "refund":10}
        ])
    );
    let again = reopen("42");
    assert_eq!(again.status.code(), Some(76));
    assert_eq!(again.stdout, out.stdout);
    receipt::browser(tmp.path(), true);
    assert_eq!(LocalMarket::open(&root).unwrap().pin(), Some(terminal));
    assert!(!buyer.join("authorized").exists());
    assert!(!order.join("replacement").exists());
    eprintln!("R1 cut at 23: wrong owner refused, 10 refunded + 130 change, one ordered close");
}

#[test]
#[ignore = "requires private pinned 2B, Vulkan worker and four native executables"]
fn native_r1_terminal() {
    let tmp = tempfile::tempdir().unwrap();
    let order = tmp.path().join("order");
    let out = buy(&order, None, Cut::BeforeIssue(4));
    success(&out);
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(trace.contains("native R1 recovered tick 4, lost ACKs=2"));
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(result["worker_quote"], json!([[43, 8]]));
    assert_eq!(result["tokens"], json!([11751, 13]));
    assert!(order.join("initial/buyer/result.bin").exists());
    assert!(!order.join("replacement").exists());
    let ledger = LocalMarket::open(&order.join("market")).unwrap();
    assert_eq!(ledger.pool().unwrap().vault_balance(&QUOTE), 242);
}

fn replacement(cut: Cut) {
    let tmp = tempfile::Builder::new()
        .prefix("native-r1-")
        .tempdir()
        .unwrap();
    fs::set_permissions(tmp.path(), Permissions::from_mode(0o700)).unwrap();
    let root = tmp.path().canonicalize().unwrap();
    if env::var_os("DREGG_NATIVE_R1_KEEP").is_some() {
        eprintln!("Retaining private run {}", tmp.keep().display());
    }
    let order = root.join("order");
    let ids = root.join("input.json");
    fs::write(&ids, "[760,6511,314,9338,369]").unwrap();
    let first = buy(&order, Some(&ids), cut);
    fs::write(root.join("first.log"), &first.stderr).unwrap();
    success(&first);
    // These diagnostics confirm the requested cut ran. Only the authenticated
    // history and cold wallet checks below constitute settlement evidence.
    let trace = String::from_utf8_lossy(&first.stderr);
    match cut {
        Cut::BeforeIssue(1) | Cut::AfterSync => {
            assert!(trace.contains("native R1 buyer stopped before tick 1: signal: 9"));
            assert!(trace.contains("native R1 recovered tick 1, lost ACKs=2"));
            assert_eq!(
                trace.contains("R1 recovered byte-identical synchronized tick 1"),
                matches!(cut, Cut::AfterSync)
            );
        }
        Cut::AfterProjection(30) => {
            assert!(trace.contains("native R1 buyer stopped before tick 2: signal: 9"));
            assert!(trace.contains("native R1 retained 1 earned ticks, incomplete group unpaid"));
        }
        _ => panic!("unexpected replacement cut"),
    }
    let result: Value = serde_json::from_slice(&first.stdout).unwrap();
    assert_eq!(result["worker_quote"], json!([[43, 2], [45, 6]]));
    assert_eq!(result["tokens"], json!([11751, 13]));
    assert_eq!(result["text"], " Paris.");
    assert_eq!(result["bytes"], json!(b" Paris."));
    assert!(!order.join("initial/buyer/result.bin").exists());
    let answer = order.join("replacement/buyer/result.bin");
    assert_eq!(result["result"], json!(answer));
    let record = fs::read(&answer).unwrap();
    assert_eq!(record.len(), 144);
    assert_eq!(
        sha256(&[&record]).as_slice(),
        fs::read(answer.with_file_name("result.pin")).unwrap()
    );
    let terminals = inspect(&order);
    let report = receipt::inspect(&order);
    assert_eq!(report["status"], "settled");
    assert_eq!(report["remaining"], 132);
    assert_eq!(
        report["legs"],
        json!([
            {"worker":43, "ticks":1, "capacity":5, "paid":2, "refund":8},
            {"worker":45, "ticks":3, "capacity":3, "paid":6, "refund":0}
        ])
    );

    // Even the earlier wallet can recover its own terminal after replacement
    // without launching a buyer or seeing the original opening of the other job.
    for ((job, worker), terminal) in [("initial", "43"), ("replacement", "45")]
        .into_iter()
        .zip(terminals)
    {
        let dir = order.join(job);
        let reply = Command::new(path("EARNED_EXIT"))
            .arg("--withdraw")
            .arg(dir.join("worker"))
            .env_clear()
            .env("DREGG_LOCAL_WORKER", worker)
            .env("DREGG_AUCTION_TIER", "Everyday80")
            .env("DREGG_MARKET_ROOT", order.join("market"))
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .stdin(File::open(dir.join("pin")).unwrap())
            .output()
            .unwrap();
        success(&reply);
        assert_eq!(reply.stdout, terminal);
    }
    let again = buy(&order, None, cut);
    success(&again);
    assert_eq!(again.stdout, first.stdout);
    fs::write(&ids, "[760]").unwrap();
    let changed = buy(&order, Some(&ids), cut);
    assert!(!changed.status.success());
    assert!(
        String::from_utf8_lossy(&changed.stderr).contains("prompt differs from the original order")
    );
    assert_eq!(inspect(&order), terminals);
    eprintln!("R1 24 + 72 paid, payouts 2 + 6, vault 250 → 242, both terminals recovered");
}

/// One real encrypted continuation, one delegated supplier payment and
/// one ordinary payment from the supplier's newly discovered proceeds.
/// Only the first invocation receives model, worker or buyer capabilities.
#[test]
#[ignore = "requires local 2B Vulkan fixture and private_purchase/private_step"]
fn earn_and_circulate() {
    const EXE: &str = env!("CARGO_BIN_EXE_market-node");
    let tmp = tempfile::tempdir().unwrap();
    let order = tmp.path().join("order");
    let market = order.join("market");
    let mut cmd = Command::new(EXE);
    cmd.arg("buy-encrypted")
        .arg(&order)
        .env("DREGG_R1_RETAIN", "1")
        .env("DREGG_COMPACT_ORDER", "0")
        .env("DREGG_AUCTION_TIER", "Everyday80")
        .env("AUDIT_PROJECTIONS", "1")
        .env_remove("DREGG_R1_PROVIDER")
        .env_remove("DREGG_NATIVE_R1")
        .env_remove("DREGG_TENDER_DIR")
        .env_remove("EARNED_EXIT");
    let earned = cmd.output().unwrap();
    success(&earned);
    let answer: Value = serde_json::from_slice(&earned.stdout).unwrap();
    assert_eq!(answer["tokens"], json!([11751, 13]));
    assert_eq!(answer["settlement"], "local_worker_retained");
    assert_eq!(answer["worker_quote"], json!([[43, 8]]));
    let head = || {
        let ledger = LocalMarket::open(&market).unwrap();
        assert_eq!(ledger.pool().unwrap().vault_balance(&QUOTE), 250);
        ledger.pin().unwrap()
    };
    let claim = head();
    // The buyer's signed receipt reports the retained close. It is exported
    // again under the same key after both payments.
    let key = tmp.path().join("receipt-key");
    let exported = receipt::export(&order, &key);
    let report = receipt::payload(&exported);
    assert_eq!(report["settlement"], "local_worker_retained");
    assert_eq!(
        (&report["status"], &report["after"], &report["remaining"]),
        (&json!("settled"), &json!(250), &json!(132))
    );
    assert_eq!(
        report["legs"],
        json!([{"worker":43, "ticks":4, "capacity":5, "paid":8, "refund":2}])
    );
    let delivery = order.join("initial");
    let funding = fs::read(delivery.join("pin")).unwrap();
    let channel: Pin = funding[32..64].try_into().unwrap();
    assert!(LocalMarket::open(&market)
        .unwrap()
        .pool()
        .unwrap()
        .has_retained(channel));
    let worker = delivery.join("worker");
    let supplier = tmp.path().join("supplier");
    let downstream = tmp.path().join("downstream");
    let call = |args: &[&str]| {
        let output = Command::new(EXE)
            .env_clear()
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .env("DREGG_AUCTION_TIER", "Everyday80")
            .stdin(Stdio::null())
            .args(args)
            .output()
            .unwrap();
        success(&output);
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    // The worker receives only its six private fixture records. Neither
    // supplier has access to the worker's key or prior job as an input.
    let isolated = tmp.path().join("worker");
    fs::create_dir(&isolated).unwrap();
    fs::set_permissions(&isolated, Permissions::from_mode(0o700)).unwrap();
    for name in [
        "opening",
        "claim.pin",
        "key",
        "earned",
        "retain-intent.sig",
        "retained-note.bin",
    ] {
        fs::copy(worker.join(name), isolated.join(name)).unwrap();
    }
    let ledger = market.to_str().unwrap();
    let supplier = supplier.to_str().unwrap();
    let downstream = downstream.to_str().unwrap();
    let worker = isolated.to_str().unwrap();
    let s = call(&["note-wallet", supplier]);
    let d = call(&["note-wallet", downstream]);
    assert_ne!(s["owner"], d["owner"]);
    let dest = format!("{supplier}/descriptor");
    let first = ["r1-pay", ledger, worker, &dest, "5", "6"];
    let a = call(&first);
    assert_eq!(
        (a["payment"].as_u64(), a["change"].as_u64()),
        (Some(5), Some(3))
    );
    let paid = head();
    assert_ne!(claim, paid);
    assert!(!LocalMarket::open(&market)
        .unwrap()
        .pool()
        .unwrap()
        .has_retained(channel));
    let ap = a["pin"].as_str().unwrap();
    assert_eq!(call(&["note-open", ledger, supplier, ap, "0"])["amount"], 5);
    let next = format!("{downstream}/descriptor");
    let second = ["note-pay", ledger, supplier, ap, "0", &next, "4", "4"];
    let b = call(&second);
    let bp = b["pin"].as_str().unwrap();
    let complete = head();
    assert_eq!(call(&["note-open", ledger, worker, ap, "1"])["amount"], 3);
    assert_ne!(paid, complete);
    assert_eq!(
        call(&["note-open", ledger, downstream, bp, "0"])["amount"],
        4
    );
    assert_eq!(call(&["note-open", ledger, supplier, bp, "1"])["amount"], 1);
    for (args, original) in [(&first[..], &a), (&second[..], &b)] {
        let reopened = call(args);
        assert_eq!(reopened["recovered"], true);
        assert_eq!(reopened["pin"], original["pin"]);
        assert_eq!(original["public_out"], 0);
    }
    assert_eq!(head(), complete);
    assert!(receipt::export(&order, &key) == exported);
    let ledger = LocalMarket::open(&market).unwrap();
    assert_eq!(ledger.predecessor(complete).unwrap(), Some(paid));
    assert_eq!(ledger.predecessor(paid).unwrap(), Some(claim));
    eprintln!("retained R1 worker 8; first {a}; onward {b}");
}
