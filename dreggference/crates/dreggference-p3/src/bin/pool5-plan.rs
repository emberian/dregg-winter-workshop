//! Unsigned S03 deployment plans and deployment records (`dreggference_p3::deployment`).
//!
//! `pool5-plan <modules-dir> <fresh-plan.json>`: plan the directory `scripts/emit-pool5`
//! wrote (its `schedule.json` names the chain, deployer, first nonce and ExitP). No RPC or
//! signing.
//! `pool5-plan verify <plan.json> <rpc-url> <bootstrap-tx> [<last-exitp-tx>] <fresh-record.json>`:
//! read the chain through `curl` with read-only methods, check the CREATEs, every runtime,
//! the vault configuration and the router callback, then write the record the wallet serves
//! as `ethereum-deployment.json`. An ExitP plan also needs the hash of its last CREATE.
use dreggference_p3::deployment::{Result, plan, unhex, verify};
use serde_json::{Value, json};
use std::{env, fs, io::Write, path::Path};

fn transaction(raw: &str) -> Result<String> {
    let tx = raw.to_lowercase();
    if tx.len() != 66 || !tx.starts_with("0x") || unhex(&json!(tx)).is_err() {
        return Err(format!("bad transaction hash {raw}").into());
    }
    Ok(tx)
}

fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let args = args.iter().map(String::as_str).collect::<Vec<_>>();
    let read = |path: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(path)?)?) };
    let (value, output) = match args.as_slice() {
        [dir, output] if *dir != "verify" => (plan(Path::new(dir))?, *output),
        ["verify", plan, url, tx, output] => {
            (verify(&read(plan)?, url, &transaction(tx)?, None)?, *output)
        }
        ["verify", plan, url, tx, exit, output] => {
            let exit = transaction(exit)?;
            (verify(&read(plan)?, url, &transaction(tx)?, Some(&exit))?, *output)
        }
        _ => {
            return Err("usage: pool5-plan <modules-dir> <fresh-plan.json>\n       \
                        pool5-plan verify <plan.json> <rpc-url> <bootstrap-tx> [<last-exitp-tx>] <fresh-record.json>"
                .into());
        }
    };
    let mut bytes = serde_json::to_vec_pretty(&value)?;
    bytes.push(b'\n');
    fs::File::create_new(output)?.write_all(&bytes)?;
    Ok(())
}
