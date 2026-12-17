//! Real model-backed checks for the native market-node commands.
//! No test implements a forward, verifier, settlement policy or transport.
#![cfg(unix)]

use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[path = "market_audit/interrupt.rs"]
mod interrupt;
#[path = "market_audit/many.rs"]
mod many;
#[path = "market_audit/transfer.rs"]
mod transfer;

fn model() -> PathBuf {
    std::env::var_os("DREGG_BONSAI_2B_GGUF")
        .expect("set DREGG_BONSAI_2B_GGUF")
        .into()
}

fn node() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_market-node"));
    cmd.env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .stdin(Stdio::null());
    cmd
}

fn audit(action: &str, requests: &Path, archive: &Path) -> Value {
    let result = node()
        .arg(action)
        .arg(model())
        .arg(requests)
        .arg(archive)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{action}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    serde_json::from_slice(&result.stdout).unwrap()
}

#[test]
#[ignore = "requires pinned DREGG_BONSAI_2B_GGUF"]
fn independent_readers_after_holder_loss() {
    let dir = tempfile::tempdir().unwrap();
    let base = dir.path();
    let requests = base.join("requests.json");
    let archive = base.join("source.owp");
    fs::write(
        &requests,
        json!([[760, 314], [314, 760], [760, 279], [279, 314]]).to_string(),
    )
    .unwrap();
    let proved = audit("audit-prove", &requests, &archive);
    assert_eq!(proved["profile"], "OWP1");
    assert_eq!(proved["archive_bytes"], archive.metadata().unwrap().len());
    let rows = proved["results"].as_array().unwrap();
    assert_eq!(rows.len(), 4);
    for row in rows {
        for name in ["activation_digest", "logit_digest"] {
            assert_eq!(
                bs58::decode(row[name].as_str().unwrap())
                    .into_vec()
                    .unwrap()
                    .len(),
                32
            );
        }
        assert!(row["argmax"].as_u64().unwrap() < 248320);
    }
    assert_ne!(rows[0]["activation_digest"], rows[1]["activation_digest"]);
    assert!(audit("audit-verify", &requests, &archive) == proved);
    interrupt::check(base, &requests, &archive);
    let copies = transfer::transfer(base, &archive, &proved);
    for copy in &copies {
        assert!(
            audit("audit-verify", &requests, copy) == proved,
            "cold replay disagreed"
        );
    }
    // Preserve total row count and, in the second case, even the flattened
    // token vector. The independent request boundaries must be enforced.
    for wrong in [
        json!([[279, 314], [760, 279], [314, 760], [760, 314]]),
        json!([[760], [314, 314, 760], [760, 279], [279, 314]]),
    ] {
        fs::write(&requests, wrong.to_string()).unwrap();
        let result = node()
            .arg("audit-verify")
            .arg(model())
            .arg(&requests)
            .arg(&copies[0])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("verify projection 0:"));
    }
}
