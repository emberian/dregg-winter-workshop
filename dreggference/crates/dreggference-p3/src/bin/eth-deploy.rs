//! Plan, rehearse and verify the Ethereum deployment (`dreggference_p3::deployment`).
//!
//! `eth-deploy plan MODULES OPERATORS.json FRESH_PLAN.json`: from the directory
//! `scripts/emit-pool5 exitp CHAIN DEPLOYER NONCE MODULES` wrote, the 24 unsigned CREATEs of the
//! payment vault, routers, verifiers and ExitP programs, the P12 kernel and one inference escrow
//! per operator (`[{"worker", "workerOwner", "weiPerTick"}]`, the terms of its enrolment),
//! rehearsed on a private Anvil with the same chain id (local gas per CREATE). Needs `anvil` and
//! offline solc 0.8.30. Nothing is signed.
//! `eth-deploy payment MODULES FRESH_PLAN.json`: the payment CREATEs alone (local harnesses).
//! `eth-deploy verify PLAN.json RPC BOOTSTRAP_TX LAST_EXITP_TX LAST_ESCROW_TX OUT_DIR [NETWORK.json [PUBLIC_RPC [ETH_SERVICE_PINS.json]]]`:
//! read the chain with read-only methods, check every CREATE, runtime and configuration, write
//! `OUT_DIR/ethereum-deployment.json` and `OUT_DIR/inference-deployment.json`, and rewrite the
//! `ethereum` section of a `dreggfi-network/1` description in place, and the browser buyer's
//! `eth-service-pins.json` (the chain, the shared kernel, the first operator's price and the
//! escrow code every operator's escrow must have; escrow, worker and payee come from each
//! operator's signed offer).

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
use dreggference_p3::deployment::{Operator, Result, plan, plan_ethereum, unhex, verify_ethereum};
use serde_json::{Value, json};
use std::{env, fs, io::Write, path::Path};

fn transaction(raw: &str) -> Result<String> {
    let tx = raw.to_lowercase();
    if tx.len() != 66 || !tx.starts_with("0x") || unhex(&json!(tx)).is_err() {
        return Err(format!("bad transaction hash {raw}").into());
    }
    Ok(tx)
}

fn fixed<const N: usize>(raw: &str, what: &str) -> Result<[u8; N]> {
    let bytes = unhex(&json!(raw.to_lowercase()))?;
    bytes.try_into().map_err(|_| format!("expected a {N}-byte {what}").into())
}

fn write(path: &Path, value: &Value) -> Result<()> {
    let mut bytes = serde_json::to_vec_pretty(value)?;
    bytes.push(b'\n');
    fs::File::create_new(path)
        .map_err(|e| format!("{}: {e}", path.display()))?
        .write_all(&bytes)?;
    Ok(())
}

fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let args = args.iter().map(String::as_str).collect::<Vec<_>>();
    match args.as_slice() {
        ["payment", dir, output] => write(Path::new(output), &plan(Path::new(dir))?),
        ["plan", dir, operators, output] => {
            let list: Value = serde_json::from_slice(&fs::read(operators)?)?;
            let mut parsed = Vec::new();
            for o in list.as_array().ok_or("operators: expected a JSON array")? {
                let field = |k: &str| o[k].as_str().ok_or_else(|| format!("operator {k}"));
                parsed.push(Operator {
                    worker: fixed(field("worker")?, "worker")?,
                    owner: fixed(field("workerOwner")?, "worker owner")?,
                    price: field("weiPerTick")?.parse()?,
                });
            }
            write(Path::new(output), &plan_ethereum(Path::new(dir), &parsed)?)
        }
        ["verify", plan, url, bootstrap, exit, escrow, out, rest @ ..] if rest.len() <= 3 => {
            let plan: Value = serde_json::from_slice(&fs::read(plan)?)?;
            let (payment, inference, mut section) = verify_ethereum(
                &plan, url, &transaction(bootstrap)?, &transaction(exit)?, &transaction(escrow)?)?;
            let out = Path::new(out);
            fs::create_dir_all(out)?;
            write(&out.join("ethereum-deployment.json"), &payment)?;
            write(&out.join("inference-deployment.json"), &inference)?;
            if let Some(network) = rest.first() {
                if let Some(public) = rest.get(1) {
                    section["rpc"] = json!(public);
                }
                let mut description: Value = serde_json::from_slice(&fs::read(network)?)?;
                let fields = description.as_object_mut().ok_or("network description")?;
                if fields.get("schema") != Some(&json!("dreggfi-network/1")) {
                    return Err("expected a dreggfi-network/1 description".into());
                }
                let created = section.as_object_mut().ok_or("section")?.shift_remove("created");
                let deployment = fields.entry("deployment").or_insert_with(|| json!({}));
                deployment["ethereum_created"] = created.unwrap_or(Value::Null);
                fields.insert("ethereum".into(), section);
                let mut bytes = serde_json::to_vec_pretty(&description)?;
                bytes.push(b'\n');
                fs::write(network, bytes)?;
            }
            // The browser buyer's installed Ethereum terms: the chain, the shared kernel, the price
            // (the first operator's) and the escrow code. The buyer takes each operator's escrow,
            // worker and payee from its signed offer and checks that escrow against this code.
            if let Some(pins) = rest.get(2) {
                let mut file: Value = serde_json::from_slice(&fs::read(pins)?)?;
                let first = &inference["operators"][0];
                let service = file["service"].as_object_mut().ok_or("service pins")?;
                service.insert("chain_id".into(), inference["chainId"].clone());
                service.insert("p12".into(), inference["p12"].clone());
                service.insert("unit_price".into(), first["weiPerTick"].clone());
                let code = &inference["escrowCode"];
                file["escrow_code"] = json!({
                    "masked_hash": code["maskedRuntimeHash"].as_str().ok_or("escrowCode.maskedRuntimeHash")?,
                    "immutables": code["immutables"].as_array().ok_or("escrowCode.immutables")?,
                });
                let mut bytes = serde_json::to_vec_pretty(&file)?;
                bytes.push(b'\n');
                fs::write(pins, bytes)?;
            }
            Ok(())
        }
        _ => Err("usage: eth-deploy plan MODULES OPERATORS.json FRESH_PLAN.json\n       \
                  eth-deploy payment MODULES FRESH_PLAN.json\n       \
                  eth-deploy verify PLAN.json RPC BOOTSTRAP_TX LAST_EXITP_TX LAST_ESCROW_TX OUT_DIR [NETWORK.json [PUBLIC_RPC [ETH_SERVICE_PINS.json]]]"
            .into()),
    }
}
