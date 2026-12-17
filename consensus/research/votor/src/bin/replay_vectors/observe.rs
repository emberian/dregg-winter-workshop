//! Generate disposable local test identities and sample a loopback validator.
use super::*;
use std::{fs::File, os::unix::fs::DirBuilderExt, process::Child, thread::sleep, time::Duration};

const URL: &str = "http://127.0.0.1:28421";

fn cmd(args: &[&str]) -> Result<String> {
    let result = Command::new("timeout").arg("20").args(args).output()?;
    ensure!(
        result.status.success(),
        "{} failed: {}",
        args[0],
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(String::from_utf8(result.stdout)?.trim().to_owned())
}

fn rpc(method: &str, params: Value) -> Result<Value> {
    let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params});
    let output = cmd(&[
        "curl",
        "-q",
        "--noproxy",
        "*",
        "-fsS",
        "--max-time",
        "4",
        "-H",
        "Content-Type: application/json",
        "--data-binary",
        &body.to_string(),
        URL,
    ])?;
    let mut response: Value = serde_json::from_str(&output)?;
    ensure!(
        response["id"] == 1 && response.get("error").is_none() && response.get("result").is_some(),
        "RPC failed: {method}"
    );
    Ok(response["result"].take())
}

fn finalized() -> Result<u64> {
    rpc("getSlot", json!([{"commitment":"finalized"}]))?
        .as_u64()
        .context("missing finalized slot")
}

struct Validator(Child);

impl Drop for Validator {
    fn drop(&mut self) {
        if matches!(self.0.try_wait(), Ok(None)) {
            let _ = Command::new("kill")
                .args(["-TERM", &self.0.id().to_string()])
                .status();
            for _ in 0..150 {
                if matches!(self.0.try_wait(), Ok(Some(_))) {
                    return;
                }
                sleep(Duration::from_millis(100));
            }
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

pub fn collect(dir: &Path, shim: &Path) -> Result<()> {
    let shim = shim.canonicalize()?;
    ensure!(
        shim.is_file() && cmd(&["solana-test-validator", "--version"])?.contains("4.5.0"),
        "expected Agave 4.5.0 and loopback shim"
    );
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    let payer = dir.join("test-payer.json");
    let stake = dir.join("test-stake.json");
    let payer = payer.to_str().context("payer path")?;
    let stake = stake.to_str().context("stake path")?;
    for key in [payer, stake] {
        cmd(&[
            "solana-keygen",
            "new",
            "--silent",
            "--no-bip39-passphrase",
            "-o",
            key,
        ])?;
    }
    let pk = cmd(&["solana-keygen", "pubkey", payer])?;
    let log = File::create(dir.join("stdout.log"))?;
    let mut process = Validator(
        Command::new("solana-test-validator")
            .args(["--alpenglow", "--quiet", "--ledger"])
            .arg(dir.join("ledger"))
            .args([
                "--bind-address",
                "127.0.0.1",
                "--rpc-port",
                "28421",
                "--faucet-port",
                "28423",
                "--dynamic-port-range",
                "28500-28600",
                "--slots-per-epoch",
                "32",
                "--mint",
                &pk,
            ])
            .env("LD_PRELOAD", shim)
            .stderr(log.try_clone()?)
            .stdout(log)
            .spawn()?,
    );
    let mut samples = Vec::new();
    let mut doc = json!({});
    for _ in 0..550 {
        ensure!(
            process.0.try_wait()?.is_none(),
            "local validator stopped; see stdout.log"
        );
        sleep(Duration::from_millis(200));
        let Ok(slot) = finalized() else { continue };
        if slot < 3 + 32 * samples.len() as u64 {
            continue;
        }
        ensure!(slot / 32 == samples.len() as u64, "missed expected epoch");
        if samples.is_empty() {
            ensure!(
                rpc("getBalance", json!([pk]))?["value"]
                    .as_u64()
                    .unwrap_or(0)
                    > 0,
                "unexpected validator"
            );
            doc["schedule"] = rpc("getEpochSchedule", json!([]))?;
        }
        let tables = (0..4)
            .map(|epoch| rpc("getVatActiveSetRankMap", json!([epoch * 32])))
            .collect::<Result<Vec<_>>>()?;
        if samples.is_empty() {
            let vote = tables[0]["value"]["validators"][0]["votePubkey"]
                .as_str()
                .context("vote")?;
            cmd(&[
                "solana",
                "--url",
                URL,
                "--keypair",
                payer,
                "create-stake-account",
                stake,
                "100",
            ])?;
            let account = cmd(&["solana-keygen", "pubkey", stake])?;
            doc["delegation"] = json!(cmd(&[
                "solana",
                "--url",
                URL,
                "--keypair",
                payer,
                "delegate-stake",
                &account,
                vote
            ])?);
            doc["confirmed_by"] = json!(finalized()?);
        }
        println!("sampled slot {slot}");
        samples.push(tables);
        if samples.len() == 3 {
            doc["samples"] = Value::Array(samples.into_iter().map(Value::Array).collect());
            fs::write(dir.join("samples.json"), serde_json::to_vec(&doc)?)?;
            return Ok(());
        }
    }
    bail!("timeout sampling local epochs")
}
