//! Start with a fresh Anvil escrow, empty browser store and disposable GPU
//! identity. The browser retains the final encrypted reply, departs before
//! authorizing the last tick, and resumes from its own durable records.
#[path = "../src/driver/fixture.rs"]
mod fixture;
#[path = "../src/driver/local_chain.rs"]
#[allow(dead_code)] // Shares deployment code with other native lease tests.
mod local_chain;

use anyhow::{ensure, Context, Result};
use dreggference_lease::eth;
use fixture::{directory, now, put_json, ChildGuard};
use local_chain::{Chain, PRICE};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    net::TcpListener,
    os::unix::fs::symlink,
    path::PathBuf,
    process::Command,
    thread::sleep,
    time::{Duration, Instant},
};

#[test]
#[ignore = "Chrome, Playwright, built browser guest, private Vulkan worker, pinned 2B model, Anvil & solc"]
fn recover_original_answer_after_browser_departure() -> Result<()> {
    run(false)
}

#[test]
#[ignore = "as above, with the private supervisor retaining the final ciphertext"]
fn recover_with_only_the_query_saved_in_the_browser() -> Result<()> {
    run(true)
}

fn run(retain_at_operator: bool) -> Result<()> {
    let web = env::var_os("DWW_WEB")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../web"));
    let worker = fs::canonicalize(env::var("DWW_TEST_GPU_WORKER")?)?;
    let model = fs::canonicalize(env::var("DREGG_BONSAI_2B_GGUF")?)?;
    let (code, kernel) = local_chain::artifacts()?;
    let chain = Chain::new()?;
    let installation = tempfile::tempdir()?;
    let operator = installation.path().join("operator");
    let bank = chain.deploy_bank(&operator, &code, &kernel)?;
    let deployment = operator.join("deployment.json");
    fs::rename(operator.join("native-deployment.json"), &deployment)?;
    let config: Value = serde_json::from_slice(&fs::read(deployment)?)?;
    let rpc = url::Url::parse(config["rpc"].as_str().context("missing fixture URL")?)?;
    ensure!(rpc.host_str() == Some("127.0.0.1") && bank.chain == 31337);
    let anvil = rpc.port().context("missing Anvil port")?;

    let bin = installation.path().join("bin");
    directory(&bin)?;
    symlink(worker, bin.join("llama-dark-pouw-worker"))?;
    let port = TcpListener::bind(("127.0.0.1", 0))?
        .local_addr()?
        .port()
        .to_string();
    let supervisor = env!("CARGO_BIN_EXE_supervisor");
    let mut serve = Command::new(supervisor);
    serve
        .args(["serve", "--eth", "--port", &port, "--model"])
        .arg(&model)
        .arg("--root")
        .arg(&operator);
    if retain_at_operator {
        serve.arg("--keep-final-reply");
    }
    let mut service = ChildGuard(serve.spawn()?);
    let url = format!("http://127.0.0.1:{port}/offer");
    let deadline = Instant::now() + Duration::from_secs(60);
    loop {
        ensure!(
            service.0.try_wait()?.is_none(),
            "supervisor exited during startup"
        );
        ensure!(
            Instant::now() < deadline,
            "private operator did not become ready"
        );
        if let Ok(reply) = ureq::get(&url).timeout(Duration::from_secs(1)).call() {
            let offer: Value = serde_json::from_reader(reply.into_reader())?;
            if offer["status"] == "ready" {
                ensure!(offer["pool"] == eth::encode(&bank.contract));
                break;
            }
        }
        sleep(Duration::from_millis(100));
    }

    // Only loopback. The existing harness installs an in-memory wallet
    // for Anvil and redirects the fixture origin to a private TLS server.
    let reference = installation.path().join("expected.json");
    let mut harness = Command::new("node");
    harness
        .env_remove("BUYER_ANSWER_SUPERVISOR")
        .env_remove("BUYER_ANSWER_ROOT");
    if retain_at_operator {
        harness
            .env("BUYER_ANSWER_SUPERVISOR", supervisor)
            .env("BUYER_ANSWER_ROOT", &operator);
    }
    let browser = harness
        .current_dir(web)
        .env("BUYER_CAPTURE", "1")
        .env("BUYER_CAPTURE_RECORD", &reference)
        .env("BUYER_ANVIL_PORT", anvil.to_string())
        .args(["scripts/buyer-session-check.mjs", &port])
        .arg(&model)
        .arg("1")
        .status()?;
    ensure!(browser.success(), "browser purchase and recovery failed");
    let dirs = fs::read_dir(operator.join("leases"))?.collect::<std::io::Result<Vec<_>>>()?;
    ensure!(dirs.len() == 1, "expected one browser lease");
    let mut channel = [0; 32];
    hex::decode_to_slice(dirs[0].file_name().as_encoded_bytes(), &mut channel)?;
    let answer: Value = serde_json::from_slice(&fs::read(reference)?)?;
    ensure!(
        answer["channel"] == hex::encode(channel),
        "recovered a different browser order"
    );
    let settled = dirs[0].path().join("settled.json");
    let deadline = Instant::now() + Duration::from_secs(60);
    while !settled.try_exists()? {
        ensure!(
            service.0.try_wait()?.is_none() && Instant::now() < deadline,
            "no settlement for browser lease"
        );
        sleep(Duration::from_millis(100));
    }
    let record: Value = serde_json::from_slice(&fs::read(settled)?)?;
    let mut tx = [0; 32];
    hex::decode_to_slice(
        record["hash"]
            .as_str()
            .and_then(|s| s.strip_prefix("0x"))
            .context("missing transaction")?,
        &mut tx,
    )?;
    let paid = eth::statement(&bank, &channel, &tx, 3, bank.price)?;
    drop(service);
    if retain_at_operator {
        // A fresh process after shutdown can export the same authenticated
        // ciphertext. The owner alone holds the private query capsule.
        let handoff = installation.path().join("handoff");
        directory(&handoff)?;
        let artifact = handoff.join("reply");
        let request = answer["request_sha256"]
            .as_str()
            .context("missing request binding")?;
        let export = Command::new(supervisor)
            .env_clear()
            .args(["answer", "--root"])
            .arg(&operator)
            .args([
                "--channel",
                &hex::encode(channel),
                "--request",
                request,
                "--output",
            ])
            .arg(&artifact)
            .output()?;
        ensure!(
            export.status.success(),
            "could not export the saved reply after shutdown"
        );
        ensure!(
            answer["reply_pin"] == hex::encode(Sha256::digest(fs::read(artifact)?)),
            "the returning browser and the stopped service disagree on the signed reply"
        );
    } else {
        ensure!(
            !dirs[0].path().join("answer-96").try_exists()?,
            "unexpected reply retention"
        );
    }
    ensure!(
        chain.count(bank.worker)? == 1 && paid.wei == 3 * PRICE && paid.refundable_wei == PRICE
    );
    println!("One funding call, three paid ticks, one refundable tick and one worker transaction.");
    Ok(())
}
