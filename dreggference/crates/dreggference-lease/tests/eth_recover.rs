//! Model-free recovery in a fresh supervisor process, over disposable Anvil.
#[path = "../src/driver/fixture.rs"]
mod fixture;
#[path = "../src/driver/local_chain.rs"]
#[allow(dead_code)] // Extra driver methods are used in the buyer and service tests.
mod local_chain;

use anyhow::{ensure, Context, Result};
use dreggference_lease::eth::{self, atomic_write, Bank};
use fixture::{directory, now, put_json, ChildGuard};
use local_chain::Chain;
use serde_json::{json, Value};
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn recover(root: &Path) -> Result<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_supervisor"))
        .args(["recover", "--eth", "--root"])
        .arg(root)
        .env_clear()
        .current_dir(root)
        .output()?)
}

#[test]
#[ignore = "local Foundry, cached solc 0.8.30 and Zku1SemVmVerifier.init.bin"]
fn fresh_operator_can_collect_once_without_model_or_buyer() -> Result<()> {
    let (code, verifier) = local_chain::artifacts()?;
    let private = tempfile::tempdir()?;
    let root = private.path().join("operator");
    let chain = Chain::new()?;
    let (order, secret, bank) = chain.fund_order(&root, &code, &verifier)?;
    fs::rename(
        root.join("native-deployment.json"),
        root.join("deployment.json"),
    )?;
    // Only the payment state survives. No listener, worker key or model.
    fs::rename(
        root.join("worker.key"),
        private.path().join("offline-worker"),
    )?;
    let stage = tempfile::tempdir_in(&root)?;
    let lease = eth::stage_service(&bank, &root, stage.path(), &order.channel, &secret, None)?;
    let name = hex::encode(order.channel);
    let dir = root.join("leases").join(&name);
    fs::rename(stage.path().join(&name), &dir)?;
    fs::File::open(root.join("leases"))?.sync_all()?;
    eth::deliver_service(
        &bank,
        &dir,
        &order.channel,
        &order.frame(&lease, 1),
        24,
        &lease,
    )?;
    drop(bank);
    drop(stage);

    let lock = fs::File::create(root.join("operator.lock"))?;
    lock.try_lock()?;
    ensure!(!recover(&root)?.status.success());
    drop(lock);
    let key = root.join("signer.key");
    let signer = fs::read(&key)?;
    atomic_write(&key, &order.payer_key)?;
    ensure!(!recover(&root)?.status.success());
    ensure!(!dir.join("claim.json").try_exists()? && chain.count(order.signer)? == 0);

    atomic_write(&key, &signer)?;
    let bank = Bank::open_service(&root)?;
    for _ in 0..2 {
        let output = recover(&root)?;
        ensure!(
            output.status.success(),
            "recovery: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        ensure!(serde_json::from_slice::<Value>(&output.stdout)? == json!({"scanned_leases":1}));
        // Check the actual payment, not the scanner's lease count.
        let paid: Value = serde_json::from_slice(&fs::read(dir.join("settled.json"))?)?;
        let mut hash = [0; 32];
        hex::decode_to_slice(
            paid["hash"]
                .as_str()
                .and_then(|s| s.strip_prefix("0x"))
                .context("missing receipt")?,
            &mut hash,
        )?;
        order.check_paid(&chain, &bank, &hash, 1)?;
    }
    order.refund(&chain, &bank)
}
