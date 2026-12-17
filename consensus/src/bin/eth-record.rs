//! Records a chain of Ethereum light-client data from a beacon node's standard API: the best
//! updates of `--count` consecutive sync-committee periods from `--period` on
//! (`/eth/v1/beacon/light_client/updates`), and the bootstrap at the finalized block of the first
//! update (`/eth/v1/beacon/light_client/bootstrap/{root}`). The file holds the node's update items
//! unchanged, in period order, and its bootstrap body unchanged: `{"checkpoint": root, "bootstrap":
//! {version, data}, "updates": [{version, data}, ...]}`. Nodes prune old light-client data, so a
//! recording is kept as captured.
//!
//! The updates are requested in pages of at most `MAX_REQUEST_LIGHT_CLIENT_UPDATES` (128). A public
//! endpoint balances requests over nodes that prune differently, so each period a page lacks is
//! asked for alone, up to `ATTEMPTS` times, before the recording fails.
//!
//! The recorder checks only the shape the Lean checker (`eth-light-check`, module
//! `Dreggference.Finality.EthereumCheck`) needs to find: every item is Fulu, the updates' attested
//! headers lie in consecutive periods, and the bootstrap header is the first update's finalized
//! header. Everything a light client verifies is left to that checker.
//!
//! `eth-record [--beacon URL] [--period P] [--count N] [--out FILE]`; without `--period`, the
//! last `N` complete periods: those before the period of the node's finalized slot, whose best
//! update can still change. Requests carry a generic user agent and no key.
use serde_json::Value;
use std::{env, fs, process::Command, thread, time::Duration};

type Result<T> = std::result::Result<T, String>;
const PERIOD: u64 = 8192;
const MAINNET_BEACON: &str = "https://ethereum-beacon-api.publicnode.com";
/// `MAX_REQUEST_LIGHT_CLIENT_UPDATES` of the consensus specs (Altair light-client networking).
const PAGE: u64 = 128;
const ATTEMPTS: u32 = 8;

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

/// The text of each element of a JSON array body, unchanged: the spans between the top-level
/// commas, found by tracking string literals and nesting depth.
fn elements(body: &str) -> Result<Vec<&str>> {
    let inner = body.trim().strip_prefix('[').and_then(|b| b.strip_suffix(']')).ok_or("updates: not an array")?;
    let (mut out, mut depth, mut in_str, mut escaped, mut start) = (vec![], 0i64, false, false, 0);
    for (i, c) in inner.char_indices() {
        if in_str {
            match (escaped, c) {
                (true, _) => escaped = false,
                (false, '\\') => escaped = true,
                (false, '"') => in_str = false,
                _ => {}
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '{' | '[' => depth += 1,
            '}' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(inner[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if !inner[start..].trim().is_empty() {
        out.push(inner[start..].trim());
    }
    Ok(out)
}

/// The updates the node returns for periods `start..start + count`: each item's period, text and
/// value, checked to be Fulu and attested in a period of the range, at most one per period.
fn request(beacon: &str, start: u64, count: u64) -> Result<Vec<(u64, String, Value)>> {
    let body = get(&format!("{beacon}/eth/v1/beacon/light_client/updates?start_period={start}&count={count}"))?;
    let mut out: Vec<(u64, String, Value)> = vec![];
    for text in elements(&body)? {
        let item = parse(text)?;
        let period = slot(&fulu(&item)?["attested_header"]["beacon"]["slot"])? / PERIOD;
        if period < start || period >= start + count || out.iter().any(|(p, _, _)| *p == period) {
            return Err(format!("an update attested in period {period} for periods {start}..{}", start + count));
        }
        out.push((period, text.to_string(), item));
    }
    Ok(out)
}

/// The best updates of periods `start..start + count`, one page: the page as one request, then
/// each period it lacked asked for alone, up to `ATTEMPTS` times, in period order.
fn page(beacon: &str, start: u64, count: u64) -> Result<Vec<(String, Value)>> {
    let mut got = request(beacon, start, count)?;
    for period in start..start + count {
        let mut attempt = 0;
        while !got.iter().any(|(p, _, _)| *p == period) {
            attempt += 1;
            if attempt > ATTEMPTS {
                return Err(format!("no update for period {period} in {ATTEMPTS} requests"));
            }
            eprintln!("eth-record: period {period} missing, asked for alone (attempt {attempt} of {ATTEMPTS})");
            thread::sleep(Duration::from_secs(1));
            got.extend(request(beacon, period, 1)?);
        }
    }
    got.sort_by_key(|(p, _, _)| *p);
    Ok(got.into_iter().map(|(_, text, item)| (text, item)).collect())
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
            finalized.checked_sub(count).ok_or("too few periods")?
        }
    };

    let mut updates = Vec::with_capacity(count as usize);
    let mut from = start;
    while from < start + count {
        let n = PAGE.min(start + count - from);
        updates.extend(page(&beacon, from, n)?);
        from += n;
    }

    // The checkpoint: the finalized block of the first update, as the node names it.
    let finalized = &fulu(&updates[0].1)?["finalized_header"]["beacon"];
    let header = parse(&get(&format!("{beacon}/eth/v1/beacon/headers/{}", slot(&finalized["slot"])?))?)?;
    let message = &header["data"]["header"]["message"];
    for field in ["slot", "proposer_index", "parent_root", "state_root", "body_root"] {
        if message[field] != finalized[field] {
            return Err(format!("the node's block at the finalized slot differs in {field}"));
        }
    }
    let root = header["data"]["root"].as_str().ok_or("block root")?.to_string();

    // Nodes keep bootstraps for some checkpoints only, and not all the same ones.
    let url = format!("{beacon}/eth/v1/beacon/light_client/bootstrap/{root}");
    let mut bootstrap_body = get(&url);
    for attempt in 2..=ATTEMPTS {
        let Err(e) = &bootstrap_body else { break };
        eprintln!("eth-record: {e} (attempt {attempt} of {ATTEMPTS})");
        thread::sleep(Duration::from_secs(1));
        bootstrap_body = get(&url);
    }
    let bootstrap_body = bootstrap_body?;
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
    let texts: Vec<&str> = updates.iter().map(|(t, _)| t.as_str()).collect();
    let file = format!(
        "{{\"checkpoint\":\"{root}\",\"bootstrap\":{},\"updates\":[{}]}}\n",
        bootstrap_body.trim(),
        texts.join(",")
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
