//! A real R1 purchase across independent processes. The provider gets
//! only a private loopback socket to the C++ worker and a pinned iroh peer.
#![cfg(unix)]

#[path = "r1_support/receipt.rs"]
mod receipt;

use dreggference_node::paid_service::{peer, r1_link};
use dreggference_sdk::dreggfi_router::local_market::LocalMarket;
use dreggference_wire::tab_voucher::TabTickFrame;
use serde_json::{json, Value};
use std::{
    env, fs,
    os::unix::fs::DirBuilderExt,
    path::Path,
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

struct Provider(Child);
impl Drop for Provider {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn launch(dir: &Path, buyer: &str, lose_ack: bool) -> (Provider, String) {
    fs::DirBuilder::new().mode(0o700).create(dir).unwrap();
    let expected = r1_link::identity(&dir.join("identity")).unwrap();
    let mut child = Provider(
        Command::new(env::var_os("PRIVATE_PURCHASE").unwrap())
            .env_remove("DREGG_R1_DROP_FINAL_ACK")
            .args(["r1-provider", "127.0.0.1:0"])
            .arg(dir)
            .arg(buyer)
            .env_remove("DREGG_MARKET_ROOT")
            .env_remove("DREGG_R1_IDENTITY")
            .env_remove("DREGG_R1_PROVIDER")
            .env_remove("PRIVATE_SKETCH_DIR")
            .env_remove("PRIVATE_BUYER")
            .env_remove("DREGG_LOCAL_BUYER")
            .env("DREGG_LOCAL_WORKER", "43")
            .envs(lose_ack.then_some(("DREGG_R1_DROP_FINAL_ACK", "1")))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let start = Instant::now();
    loop {
        if let Ok(addr) = fs::read_to_string(dir.join("ready")) {
            assert_eq!(peer::parse(&addr).unwrap().id, expected);
            return (child, addr);
        }
        assert!(child.0.try_wait().unwrap().is_none() && start.elapsed() < Duration::from_secs(15));
        std::thread::sleep(Duration::from_millis(25));
    }
}

#[test]
#[ignore = "requires native private_purchase"]
fn wrong_caller_gets_no_job() {
    let t = tempfile::tempdir().unwrap();
    let allowed = r1_link::identity(&t.path().join("allowed")).unwrap();
    let other = t.path().join("other");
    r1_link::identity(&other).unwrap();
    let provider = t.path().join("provider");
    let (mut server, addr) = launch(&provider, &allowed.to_string(), false);
    assert!(r1_link::Link::connect(&addr, &other).is_err());
    assert!(!server.0.wait().unwrap().success());
    assert!(!provider.join("job").exists());
}

#[test]
#[ignore = "requires pinned 2B, native buyer/controller, exit wallet and Vulkan operator"]
fn paid_peer() {
    purchase(false)
}

#[test]
#[ignore = "requires private_purchase with test-funding-interruption and a pinned live R1 worker"]
fn collect_after_loss() {
    purchase(true)
}

fn purchase(lose_ack: bool) {
    let t = tempfile::tempdir().unwrap();
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(t.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let ids = t.path().join("input.json");
    fs::write(&ids, "[760,6511,314,9338,369]").unwrap();
    let buyer = t.path().join("buyer");
    let id = r1_link::identity(&buyer).unwrap();
    let provider = t.path().join("provider");
    let (mut server, addr) = launch(&provider, &id.to_string(), lose_ack);
    let order = t.path().join("order");
    let result = Command::new(env!("CARGO_BIN_EXE_market-node"))
        .arg("buy-encrypted")
        .arg(&order)
        .arg("--ids")
        .arg(&ids)
        .env("DREGG_R1_PROVIDER", addr)
        .env("DREGG_R1_IDENTITY", buyer)
        .env("DREGG_COMPACT_ORDER", "0")
        .env("AUDIT_PROJECTIONS", "1")
        .env_remove("DPW_LIVE_WORKER_BIN")
        .env_remove("DREGG_TENDER_DIR")
        .env_remove("DREGG_R1_CUT_BEFORE_ISSUE")
        .env_remove("DREGG_R1_CUT_AFTER_SYNC")
        .env_remove("DREGG_R1_CUT_AFTER_PROJECTION")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(server.0.wait().unwrap().success());
    let remote = provider.join("job");
    let local = order.join("initial/worker");
    assert!(!local.join("key").exists());
    assert!(
        fs::read(remote.join("public")).unwrap() == fs::read(local.join("operator.pin")).unwrap()
    );
    let frame = fs::read(remote.join("earned")).unwrap();
    assert_eq!(TabTickFrame::from_wire_bytes(&frame).unwrap().tick, 4);
    assert!(!order.join("replacement").exists());
    let root = order.join("market");
    let provider_collect = || {
        let o = Command::new(env::var_os("PRIVATE_PURCHASE").unwrap())
            .arg("r1-collect")
            .arg(&remote)
            .env_clear()
            .env("DREGG_MARKET_ROOT", &root)
            .env("DREGG_LOCAL_WORKER", "43")
            .env("EARNED_EXIT", env::var_os("EARNED_EXIT").unwrap())
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        let pin: [u8; 32] = o.stdout.try_into().unwrap();
        pin
    };
    let result = if lose_ack {
        assert!(!result.status.success());
        assert!(
            String::from_utf8_lossy(&result.stderr)
                .contains("awaiting independent R1 operator collection"),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(order.join("initial/buyer/result.pin").is_file());
        assert!(!remote.join("claim.bin").exists());
        assert_eq!(
            TabTickFrame::from_wire_bytes(&fs::read(local.join("earned")).unwrap())
                .unwrap()
                .tick,
            3
        );
        assert_eq!(
            LocalMarket::open(&root)
                .unwrap()
                .pool()
                .unwrap()
                .vault_balance(&[9; 32]),
            250
        );
        // Only the authoritative ledger remains at its enrolled location.
        // No private files from the buyer are given to the cold provider.
        fs::rename(order.join("initial"), t.path().join("buyer-offline")).unwrap();
        fs::rename(remote.join("ledger.bin"), t.path().join("missing-cache")).unwrap();
        let first = provider_collect();
        assert!(
            fs::read(remote.join("ledger.bin")).unwrap()
                == fs::read(t.path().join("missing-cache")).unwrap()
        );
        assert_eq!(first, provider_collect());
        fs::rename(t.path().join("buyer-offline"), order.join("initial")).unwrap();
        let again = Command::new(env!("CARGO_BIN_EXE_market-node"))
            .arg("buy-encrypted")
            .arg(&order)
            .env_remove("DPW_LIVE_WORKER_BIN")
            .env_remove("DREGG_R1_PROVIDER")
            .env_remove("DREGG_R1_IDENTITY")
            .env_remove("DREGG_TENDER_DIR")
            .env("DREGG_COMPACT_ORDER", "0")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(
            TabTickFrame::from_wire_bytes(&fs::read(local.join("earned")).unwrap())
                .unwrap()
                .tick,
            3
        );
        assert!(!local.join("claim.bin").exists());
        again
    } else {
        for record in ["earned", "claim.pin", "claim.bin", "credit"] {
            assert!(
                fs::read(remote.join(record)).unwrap() == fs::read(local.join(record)).unwrap(),
                "{record}"
            );
        }
        result
    };
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let output: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(output["tokens"], json!([11751, 13]));
    assert_eq!(output["worker_quote"], json!([[43, 8]]));
    let recovered = provider_collect();
    let pin = fs::read(order.join("initial/pin")).unwrap();
    let ledger = LocalMarket::open(&order.join("market")).unwrap();
    let terminal = ledger
        .first_spend(pin[32..64].try_into().unwrap())
        .unwrap()
        .unwrap();
    assert_eq!(recovered, terminal);
    assert_eq!(ledger.pin(), Some(terminal));
    assert_eq!(
        ledger.predecessor(terminal).unwrap().unwrap().as_slice(),
        &pin[..32]
    );
    assert_eq!(ledger.pool().unwrap().vault_balance(&[9; 32]), 242);
    drop(ledger);
    let report = receipt::inspect(&order);
    assert_eq!(report["status"], "settled");
    assert_eq!(report["transport"], "peer");
    assert_eq!(report["after"], 242);
    assert_eq!(report["remaining"], 132);
    if lose_ack {
        receipt::browser(t.path(), false);
        assert_eq!(LocalMarket::open(&root).unwrap().pin(), Some(terminal));
    }
    assert_eq!(
        report["legs"],
        json!([
            {"worker":43, "ticks":4, "capacity":5, "paid":8, "refund":2}
        ])
    );
    eprintln!(
        "96 projections, fourth ACK lost={lose_ack}, {} claim bytes, 8 withdrawn",
        fs::metadata(remote.join("claim.bin")).unwrap().len()
    );
}
