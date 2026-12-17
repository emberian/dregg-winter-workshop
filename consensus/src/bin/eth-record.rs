//! Records a chain of Ethereum light-client data from a beacon node's standard API: the best
//! updates of `--count` consecutive sync-committee periods from `--period` on
//! (`/eth/v1/beacon/light_client/updates`), and the bootstrap at the finalized block of the first
//! update (`/eth/v1/beacon/light_client/bootstrap/{root}`). The file holds the node's response
//! bodies unchanged: `{"checkpoint": root, "bootstrap": {version, data}, "updates": [{version,
//! data}, ...]}`. Nodes prune old light-client data, so a recording is kept as captured.
//!
//! The recorder checks only the shape the Lean checker (`eth-light-check`, module
//! `Dreggference.Finality.EthereumCheck`) needs to find: every item is Fulu, the updates' attested
//! headers lie in consecutive periods, and the bootstrap header is the first update's finalized
//! header. Everything a light client verifies is left to that checker.
//!
//! `eth-record [--beacon URL] [--period P] [--count N] [--out FILE]`; without `--period`, the
//! last `N` periods up to the node's finalized one. Requests carry a generic user agent and no key.
use serde_json::Value;
use std::{env, fs, process::Command};

type Result<T> = std::result::Result<T, String>;
const PERIOD: u64 = 8192;
const MAINNET_BEACON: &str = "https://ethereum-beacon-api.publicnode.com";

fn get(url: &str) -> Result<String> {
    let out = Command::new("curl")
        .args(["-sS", "--fail", "--max-time", "120", "-A", "light-client-recorder"])
        .args(["-H", "Accept: application/json", url])
        .output()
        .map_err(|e| format!("curl: {e}"))?;
    if !out.status.success() {
        return Err(format!("{url}: {}", String::from_utf8_lossy(&out.stderr).trim()));
    }
    String::from_utf8(out.stdout).map_err(|_| format!("{url}: not UTF-8"))
}

fn parse(body: &str) -> Result<Value> {
    serde_json::from_str(body).map_err(|e| format!("JSON: {e}"))
}

fn slot(v: &Value) -> Result<u64> {
    v.as_str().and_then(|s| s.parse().ok()).ok_or_else(|| "slot".to_string())
}

fn fulu(item: &Value) -> Result<&Value> {
    if item["version"] != "fulu" {
        return Err(format!("fork {}, not fulu", item["version"]));
    }
    Ok(&item["data"])
}

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned()
}

fn run() -> Result<()> {
    let args: Vec<String> = env::args().collect();
    let beacon = arg(&args, "--beacon").unwrap_or_else(|| MAINNET_BEACON.into());
    let count: u64 = match arg(&args, "--count") {
        Some(n) => n.parse().map_err(|_| "--count")?,
        None => 6,
    };
    if count == 0 {
        return Err("--count must be positive".into());
    }
    let start = match arg(&args, "--period") {
        Some(p) => p.parse().map_err(|_| "--period")?,
        None => {
            let head = parse(&get(&format!("{beacon}/eth/v1/beacon/headers/finalized"))?)?;
            let finalized = slot(&head["data"]["header"]["message"]["slot"])? / PERIOD;
            finalized.checked_sub(count - 1).ok_or("too few periods")?
        }
    };

    let updates_body = get(&format!(
        "{beacon}/eth/v1/beacon/light_client/updates?start_period={start}&count={count}"
    ))?;
    let updates = parse(&updates_body)?;
    let updates = updates.as_array().ok_or("updates: not an array")?;
    if updates.len() as u64 != count {
        return Err(format!("{} updates for {count} periods", updates.len()));
    }
    for (i, item) in updates.iter().enumerate() {
        let attested = slot(&fulu(item)?["attested_header"]["beacon"]["slot"])?;
        if attested / PERIOD != start + i as u64 {
            return Err(format!("update {i} attested in period {}", attested / PERIOD));
        }
    }

    // The checkpoint: the finalized block of the first update, as the node names it.
    let finalized = &fulu(&updates[0])?["finalized_header"]["beacon"];
    let header = parse(&get(&format!("{beacon}/eth/v1/beacon/headers/{}", slot(&finalized["slot"])?))?)?;
    let message = &header["data"]["header"]["message"];
    for field in ["slot", "proposer_index", "parent_root", "state_root", "body_root"] {
        if message[field] != finalized[field] {
            return Err(format!("the node's block at the finalized slot differs in {field}"));
        }
    }
    let root = header["data"]["root"].as_str().ok_or("block root")?.to_string();

    let bootstrap_body = get(&format!("{beacon}/eth/v1/beacon/light_client/bootstrap/{root}"))?;
    let bootstrap = parse(&bootstrap_body)?;
    if fulu(&bootstrap)?["header"]["beacon"] != *finalized {
        return Err("bootstrap header is not the first update's finalized header".into());
    }

    let out = arg(&args, "--out").unwrap_or_else(|| {
        format!(
            "{}/research/eth/mainnet-periods-{start}-{}.json",
            env!("CARGO_MANIFEST_DIR"),
            start + count - 1
        )
    });
    let file = format!(
        "{{\"checkpoint\":\"{root}\",\"bootstrap\":{},\"updates\":{}}}\n",
        bootstrap_body.trim(),
        updates_body.trim()
    );
    parse(&file)?;
    fs::write(&out, &file).map_err(|e| format!("{out}: {e}"))?;
    println!("{out}: checkpoint {root}, periods {start}..={}, {} bytes", start + count - 1, file.len());
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("eth-record: {e}");
        std::process::exit(1);
    }
}
