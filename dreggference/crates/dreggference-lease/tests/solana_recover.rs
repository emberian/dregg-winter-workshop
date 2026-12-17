//! Process-level recovery with a disposable operator. No wallet executable,
//! model, GPU identity, network listener or chain access is available here.
use anyhow::{ensure, Result};
use serde_json::{json, Value};
use std::{
    fs::{self, File, Permissions},
    os::unix::fs::PermissionsExt,
    process::Command,
};

#[test]
fn cold_scan_neither_reopens_lease_nor_fabricates_a_package() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path().join("operator");
    let leases = root.join("leases");
    let lease = leases.join("bb".repeat(32));
    for dir in [&root, &leases, &lease] {
        fs::create_dir(dir)?;
        fs::set_permissions(dir, Permissions::from_mode(0o700))?;
    }
    let owner = root.join("owner.prf");
    fs::write(&owner, [0x98; 32])?;
    fs::set_permissions(owner, Permissions::from_mode(0o600))?;
    fs::write(
        root.join("deployment.json"),
        json!({
            "pool_id":"5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a",
            "max_ticks":4,"worker_owner":"12".repeat(32),"unit_price":1,
            "sponsor_key":"3b6a27bcceb6a42d62a3a8d02a6f0d73653215771de243a63ac048a18b59da29",
            "sponsor_peer":"100.64.0.2"
        })
        .to_string(),
    )?;
    let credit = [vec![0xbb; 32], vec![0]].concat();
    fs::write(lease.join("credit"), &credit)?;
    let recover = || {
        Command::new(env!("CARGO_BIN_EXE_supervisor"))
            .arg("recover")
            .arg("--root")
            .arg(&root)
            .output()
    };
    let guard = File::create(root.join("operator.lock"))?;
    guard.try_lock()?;
    ensure!(
        !recover()?.status.success(),
        "recovery raced active operator"
    );
    drop(guard);
    for _ in 0..2 {
        let out = recover()?;
        ensure!(out.status.success(), "zero-tick scan failed");
        assert_eq!(
            serde_json::from_slice::<Value>(&out.stdout)?,
            json!({"scanned_leases":1})
        );
        assert_eq!(fs::read(lease.join("credit"))?, credit);
    }
    // Simulate an interruption between voucher publication and credit.
    // The absence of the wallet must leave the claim pending, even with
    // zero on-disk credit. No placeholder can discharge this obligation.
    fs::write(lease.join("earned"), [0x55; 108])?;
    for _ in 0..2 {
        ensure!(
            !recover()?.status.success(),
            "reported success without wallet"
        );
        assert_eq!(fs::read(lease.join("earned"))?, [0x55; 108]);
        assert_eq!(fs::read(lease.join("credit"))?, credit);
        ensure!(!lease.join("settlement.json").try_exists()?);
    }
    ensure!(!root.join("worker.key").try_exists()?);
    Ok(())
}
