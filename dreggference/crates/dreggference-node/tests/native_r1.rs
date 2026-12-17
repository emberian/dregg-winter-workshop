//! Real managed R1 on one private D12 ledger. The funding controller
//! survives. It must recover the paid prefix before tendering the suffix.
#![cfg(unix)]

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
    let mut cmd = Command::new(path("MARKET_NODE"));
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
    cmd.output().unwrap()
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
    let tmp = tempfile::tempdir().unwrap();
    let order = tmp.path().join("order");
    let out = buy(&order, None, Cut::AfterProjection(23));
    assert!(!out.status.success());
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(
        trace.contains("R1 incomplete group 1, no new voucher"),
        "{trace}"
    );
    assert!(!order.join("initial/buyer/authorized").exists());
    assert!(!order.join("initial/worker/earned").exists());
    assert!(!order.join("replacement").exists());
    let ledger = LocalMarket::open(&order.join("market")).unwrap();
    let pin = fs::read(order.join("initial/pin")).unwrap();
    assert_eq!(pin.len(), 64);
    assert_eq!(ledger.pin().unwrap().as_slice(), &pin[..32]);
    assert!(!ledger
        .pool()
        .unwrap()
        .is_nullifier_spent(&pin[32..64].try_into().unwrap()));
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
