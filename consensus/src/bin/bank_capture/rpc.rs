//! One ephemeral local validator. RPC address is fixed to loopback.
use super::*;
use std::{
    process::{Child, Command, Stdio},
    time::Instant,
};

pub(super) struct Validator(Child);
impl Drop for Validator {
    fn drop(&mut self) {
        if let Ok(None) = self.0.try_wait() {
            let _ = Command::new("kill")
                .arg("-TERM")
                .arg(self.0.id().to_string())
                .status();
            let start = Instant::now();
            while start.elapsed() < Duration::from_secs(15) {
                if let Ok(Some(_)) = self.0.try_wait() {
                    return;
                }
                sleep(Duration::from_millis(100));
            }
            let _ = self.0.kill();
        }
        let _ = self.0.wait();
    }
}

pub(super) fn launch(dir: &Path, payer: Key, upgrade: bool) -> Result<Validator> {
    let mut cmd = Command::new("solana-test-validator");
    let log = File::create(dir.join("run.log"))?;
    cmd.args(["--alpenglow", "--quiet", "--ledger"])
        .arg(dir.join("ledger"))
        .args([
            "--bind-address",
            "127.0.0.1",
            "--gossip-port",
            "29199",
            "--rpc-port",
            "28792",
            "--faucet-port",
            "28794",
            "--dynamic-port-range",
            "29200-29300",
            "--mint",
        ])
        .arg(enc(payer))
        .env("LD_PRELOAD", fs::canonicalize("loopback.so")?)
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log);
    let mut preload = |name: &str, key: Key, owner: Key, data: &[u8]| -> Result<()> {
        let path = dir.join(name);
        write_json(
            &path,
            &json!({"pubkey":enc(key),"account":{
                "data":[STANDARD.encode(data),"base64"],"executable":false,
                "lamports":10_000_000_000u64,"owner":enc(owner),"rentEpoch":0,"space":data.len()
            }}),
        )?;
        cmd.arg("--account").arg(enc(key)).arg(path);
        Ok(())
    };
    let mut vault = vec![0; VAULT_SPACE];
    vault[..8].copy_from_slice(VAULT_SEED);
    preload("vault.json", vault_key()?, bank::program(), &vault)?;
    if upgrade {
        let mut data = vec![1, 0, 0, 0, 1];
        data.extend(payer);
        data.extend(fs::read("replacement.so")?);
        preload("buffer.json", buffer_key(), bank::loader(), &data)?;
        cmd.arg("--upgradeable-program")
            .arg(enc(bank::program()))
            .arg("program.so")
            .arg(enc(payer));
    } else {
        cmd.arg("--bpf-program")
            .arg(enc(bank::program()))
            .arg("program.so");
    }
    let mut validator = Validator(cmd.spawn()?);
    for _ in 0..150 {
        if let Some(status) = validator.0.try_wait()? {
            return Err(format!(
                "validator exited {status}, see {}",
                dir.join("run.log").display()
            )
            .into());
        }
        if rpc("getSlot", json!([{"commitment":"confirmed"}]))
            .ok()
            .and_then(|s| s.as_u64())
            .is_some_and(|n| n > 1)
        {
            let balance = rpc("getBalance", json!([enc(payer),{"commitment":"confirmed"}]))?;
            require(
                balance["value"].as_u64().unwrap_or_default() > 0,
                "wrong validator",
            )?;
            return Ok(validator);
        }
        sleep(Duration::from_millis(200));
    }
    Err("validator startup timeout".into())
}
