//! A cold reader has only public deployment pins and the selected claim.
//! Distinguish the immutable payment from the changing refund balance.
#[path = "../src/driver/fixture.rs"]
mod fixture;
#[path = "../src/driver/local_chain.rs"]
#[allow(dead_code)] // Shared buyer, service and public read fixtures.
mod local_chain;

use anyhow::{ensure, Context, Result};
use dreggference_lease::{
    eth::{self, encode, Bank},
    unconditional,
};
use fixture::{directory, now, put_json, ChildGuard};
use local_chain::{Chain, PRICE, TICKS};
use serde_json::{json, Value};
use std::{fs, process::Command};

#[test]
#[ignore = "local Foundry, cached solc 0.8.30 and Zku1SemVmVerifier.init.bin"]
fn read_same_payment_across_refund_and_rollback() -> Result<()> {
    let (code, verifier) = local_chain::artifacts()?;
    let public = tempfile::tempdir()?;
    let chain = Chain::new()?;
    let (order, payment) = {
        let private = tempfile::tempdir()?;
        let root = private.path().join("operator");
        let order = chain.deploy(&root, &code, &verifier)?;
        let bank = Bank::open(&root)?;
        let lease = bank.lease(&order.channel)?;
        let dir = root.join("leases").join(hex::encode(order.channel));
        fs::copy(
            root.join("native-deployment.json"),
            public.path().join("native-deployment.json"),
        )?;
        for tick in 1..=2 {
            eth::deliver(
                &bank,
                &dir,
                &order.channel,
                &order.frame(&lease, tick),
                24 * u64::from(tick),
            )?;
        }
        let permit = unconditional(&root, &order.channel)?;
        let payment =
            eth::collect(&bank, &root, &order.channel, &permit)?.context("missing collection")?;
        order.check_paid(&chain, &bank, &payment.hash, 2)?;
        (order, payment)
    };
    let bank = Bank::open(public.path())?;
    let due = (u128::from(TICKS) - 2) * PRICE;
    let read = |refunded: bool| -> Result<Value> {
        let output = Command::new(env!("CARGO_BIN_EXE_dreggference-lease"))
            .current_dir(public.path())
            .env_clear()
            .args([
                "statement",
                ".",
                &encode(&order.channel),
                &encode(&payment.hash),
                "2",
                &PRICE.to_string(),
            ])
            .output()?;
        ensure!(
            output.status.success(),
            "statement: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let view: Value = serde_json::from_slice(&output.stdout)?;
        ensure!(view["channel"] == encode(&order.channel) && view["hash"] == encode(&payment.hash));
        ensure!(view["tick"] == 2 && view["wei"] == json!(payment.wei));
        ensure!(
            view["worker"] == encode(&order.signer)
                && view["payer"] == encode(&eth::address(&order.payer_key)?)
        );
        ensure!(view["deposit_wei"] == json!(PRICE * u128::from(TICKS)));
        ensure!(view["refunded"] == refunded);
        ensure!(view["refundable_wei"] == json!(if refunded { 0 } else { due }));
        ensure!(view["refunded_wei"] == json!(if refunded { due } else { 0 }));
        ensure!(chain.count(order.signer)? == 1 && public.path().read_dir()?.count() == 1);
        Ok(view)
    };
    let original = read(false)?;
    let snapshot = chain.call("evm_snapshot", json!([]))?;
    order.refund(&chain, &bank)?;
    let paid_back = read(true)?;
    ensure!(
        paid_back["as_of_hash"] != original["as_of_hash"]
            && paid_back["block_hash"] == original["block_hash"]
    );
    // Roll back only the refund. The selected worker transaction remains.
    ensure!(chain.call("evm_revert", json!([snapshot]))? == true);
    ensure!(read(false)? == original);
    chain.call("evm_setNextBlockTimestamp", json!([order.expiry + 1]))?;
    order.refund(&chain, &bank)?;
    let final_view = read(true)?;
    ensure!(
        final_view["as_of_hash"] != paid_back["as_of_hash"]
            && final_view["block_hash"] == original["block_hash"]
    );
    Ok(())
}
