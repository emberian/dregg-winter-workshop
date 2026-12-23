// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only Sepolia activity for the public browser. This bounded view
//! trusts one RPC endpoint and is never evidence for spending or recovery.

use anyhow::{bail, ensure, Context, Result};
use dreggference_lease::eth::{atomic_write, encode, keccak, qty, read_sepolia};
use num_bigint::BigUint;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    cmp::Reverse,
    collections::{HashMap, HashSet},
    env,
    fs::{self, File, Permissions},
    io::Write,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};

const NETWORK: u64 = 11155111;
const MAX_ROWS: usize = 100;
const MAX_MISSES: usize = 24;
const MAX_IGNORED: usize = 4096;
const MAX_BROWSER_INT: u64 = (1 << 53) - 1;
type Rpc<'a> = dyn FnMut(&str, Value) -> Result<Value> + 'a;

fn hex_data(v: &Value) -> Result<&str> {
    let s = v.as_str().context("missing hex field")?;
    ensure!(
        s.starts_with("0x") && s.as_bytes()[2..].iter().all(u8::is_ascii_hexdigit),
        "invalid hex field"
    );
    Ok(s)
}

fn fixed(v: &Value, bytes: usize) -> Result<String> {
    let s = hex_data(v)?;
    ensure!(s.len() == bytes * 2 + 2, "wrong field width");
    Ok(s.to_ascii_lowercase())
}

fn number(v: &Value) -> Result<u64> {
    let n = qty(v)?;
    ensure!(
        n <= MAX_BROWSER_INT as u128,
        "quantity exceeds browser precision"
    );
    Ok(n as u64)
}

fn wei(v: &Value) -> Result<BigUint> {
    let s = &hex_data(v)?[2..];
    ensure!(
        s.len() <= 64 && (s == "0" || !s.starts_with('0')),
        "invalid wei quantity"
    );
    BigUint::parse_bytes(s.as_bytes(), 16).context("missing wei quantity")
}

#[derive(Serialize, Deserialize, PartialEq, Eq)]
struct Contracts {
    vault: String,
    verifier: String,
    escrow: String,
}

impl Contracts {
    fn contains(&self, address: &str) -> bool {
        self.vault == address || self.verifier == address || self.escrow == address
    }
}

#[derive(Default, Serialize, Deserialize)]
struct Detail {
    name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    channel: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    ticks: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    paid_wei: Option<String>,
}

// Only successful direct calls. Spend amounts come from the vault's event,
// never from the payer, a transfer's calldata size, or transaction timing.
fn describe(c: &Contracts, to: &str, selector: &str, logs: &[Value]) -> Result<Option<Detail>> {
    let mut detail = Detail::default();
    if to == c.vault {
        detail.name = match selector {
            "0x7051a7aa" => "Deposit",
            "0xd34353c9" => "Publish root",
            _ => return Ok(None),
        }
        .to_owned();
        return Ok(Some(detail));
    }
    let topic = |s: &str| encode(&keccak(s.as_bytes()));
    let spend = topic("ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)");
    let open = topic("Opened(bytes32,address,uint64,uint64)");
    let collect = topic("Collected(bytes32,uint64,uint256)");
    let refund = topic("Refunded(bytes32,uint256)");
    for log in logs {
        let topics = log["topics"].as_array().context("missing event topics")?;
        if log["removed"] == true || topics.is_empty() {
            continue;
        }
        let issuer = fixed(&log["address"], 20)?;
        let id = fixed(&topics[0], 32)?;
        if to == c.verifier && issuer == c.vault && id == spend {
            ensure!(topics.len() == 4, "bad spend topics");
            let body = fixed(&log["data"], 64)?;
            let amount = u128::from_str_radix(&body[2..66], 16)?;
            ensure!(
                body.as_bytes()[66..90] == [b'0'; 24],
                "invalid withdrawal address"
            );
            if amount == 0 {
                detail.name = "Transfer".into();
            } else {
                detail.name = "Withdraw".into();
                detail.paid_wei = Some(amount.to_string());
            }
        } else if to == c.escrow
            && issuer == c.escrow
            && (id == open || id == collect || id == refund)
        {
            ensure!(
                topics.len() == if id == open { 3 } else { 2 },
                "bad lease topics"
            );
            let body = fixed(&log["data"], if id == refund { 32 } else { 64 })?;
            detail.channel = Some(fixed(&topics[1], 32)?);
            if id != refund {
                let ticks = u64::from_str_radix(&body[2..66], 16)?;
                ensure!(ticks <= MAX_BROWSER_INT, "ticks exceed browser precision");
                detail.ticks = Some(ticks);
            }
            if id != open {
                detail.paid_wei = Some(
                    BigUint::from_bytes_be(&hex::decode(&body[body.len() - 64..])?).to_string(),
                );
            }
            detail.name = if id == open {
                "Open lease"
            } else if id == collect {
                "Collect"
            } else {
                "Refund"
            }
            .into();
        } else {
            continue;
        }
        return Ok(Some(detail));
    }
    Ok(None)
}

#[derive(Serialize, Deserialize)]
struct Row {
    hash: String,
    block_hash: String,
    block: u64,
    from: String,
    to: String,
    value: String,
    gas: u64,
    time: u64,
    fee: String,
    data_bytes: usize,
    selector: String,
    #[serde(flatten)]
    detail: Detail,
}

#[derive(Serialize, Deserialize)]
struct Feed {
    chain_id: u64,
    head: u64,
    first: u64,
    safe: Option<u64>,
    observed: u64,
    #[serde(default)]
    partial: bool,
    contracts: Contracts,
    transactions: Vec<Row>,
}

struct Call {
    hash: String,
    block_hash: String,
    block: u64,
    index: u64,
}

impl Call {
    fn matches(&self, item: &Value, field: &str) -> Result<()> {
        ensure!(
            fixed(&item[field], 32)? == self.hash
                && fixed(&item["blockHash"], 32)? == self.block_hash
                && number(&item["blockNumber"])? == self.block
                && number(&item["transactionIndex"])? == self.index,
            "inconsistent transaction placement"
        );
        Ok(())
    }

    fn fetch(
        &self,
        rpc: &mut Rpc<'_>,
        c: &Contracts,
        stamps: &mut HashMap<String, u64>,
    ) -> Result<Option<Row>> {
        let receipt = rpc("eth_getTransactionReceipt", json!([self.hash]))?;
        self.matches(&receipt, "transactionHash")?;
        ensure!(receipt["status"] == "0x1", "unsuccessful receipt");
        if receipt.get("to") == Some(&Value::Null) {
            return Ok(None);
        }
        let to = fixed(&receipt["to"], 20)?;
        if !c.contains(&to) {
            return Ok(None);
        }
        let tx = rpc("eth_getTransactionByHash", json!([self.hash]))?;
        self.matches(&tx, "hash")?;
        let from = fixed(&tx["from"], 20)?;
        ensure!(
            fixed(&tx["to"], 20)? == to && fixed(&receipt["from"], 20)? == from,
            "receipt parties disagree"
        );
        let input = hex_data(&tx["input"])?;
        ensure!(
            input.len() >= 10 && input.len() % 2 == 0,
            "invalid calldata"
        );
        let selector = input[..10].to_ascii_lowercase();
        let logs = receipt["logs"].as_array().context("missing receipt logs")?;
        for log in logs {
            self.matches(log, "transactionHash")?;
            ensure!(
                log["removed"] == false,
                "removed event in successful receipt"
            );
        }
        let Some(detail) = describe(c, &to, &selector, logs)? else {
            return Ok(None);
        };
        let time = match stamps.get(&self.block_hash) {
            Some(&stamp) => stamp,
            None => {
                let header = block(rpc, self.block)?;
                ensure!(
                    fixed(&header["hash"], 32)? == self.block_hash,
                    "receipt block changed"
                );
                let stamp = number(&header["timestamp"])?;
                stamps.insert(self.block_hash.clone(), stamp);
                stamp
            }
        };
        let gas = number(&receipt["gasUsed"])?;
        let fee = wei(&receipt["effectiveGasPrice"])? * gas;
        ensure!(gas > 0 && fee.bits() <= 256, "invalid transaction fee");
        Ok(Some(Row {
            hash: self.hash.clone(),
            block_hash: self.block_hash.clone(),
            block: self.block,
            from,
            to,
            detail,
            selector,
            gas,
            time,
            value: wei(&tx["value"])?.to_string(),
            fee: fee.to_string(),
            data_bytes: input.len() / 2 - 1,
        }))
    }
}

fn block(rpc: &mut Rpc<'_>, n: u64) -> Result<Value> {
    let header = rpc("eth_getBlockByNumber", json!([format!("{n:#x}"), false]))?;
    ensure!(number(&header["number"])? == n, "wrong block height");
    Ok(header)
}

fn fresh(header: &Value, now: u64) -> Result<()> {
    let stamp = number(&header["timestamp"])?;
    ensure!(stamp <= now + 45 && now < stamp + 180, "stale Sepolia head");
    Ok(())
}

fn snapshot(
    network: u64,
    rpc: &mut Rpc<'_>,
    now: impl Fn() -> Result<u64>,
    vault: &Value,
    lease: &Value,
    previous: Option<Feed>,
    ignored: &str,
) -> Result<(Feed, String)> {
    ensure!(
        vault["chainId"] == network
            && lease["chainId"] == network
            && number(&rpc("eth_chainId", json!([]))?)? == network,
        "wrong network"
    );
    let contracts = Contracts {
        vault: fixed(&vault["vault"], 20)?,
        verifier: fixed(&vault["verifier"], 20)?,
        escrow: fixed(&lease["escrow"], 20)?,
    };
    let head = rpc("eth_getBlockByNumber", json!(["latest", false]))?;
    fresh(&head, now()?)?;
    let last = number(&head["number"])?;
    let head_hash = fixed(&head["hash"], 32)?;
    let mut first = last;
    for source in [vault, lease] {
        let height = source["deploymentBlock"]
            .as_u64()
            .context("missing deployment block")?;
        ensure!(
            height <= last
                && fixed(&block(rpc, height)?["hash"], 32)?
                    == fixed(&source["deploymentHash"], 32)?,
            "wrong deployment block"
        );
        first = first.min(height);
    }
    first = first.max(last.saturating_sub(3999));
    let safe = rpc("eth_getBlockByNumber", json!(["safe", false]))?;
    let safe = if safe.is_null() {
        None
    } else {
        Some(number(&safe["number"])?.min(last))
    };
    let logs = rpc(
        "eth_getLogs",
        json!([{
            "address":[contracts.vault, contracts.verifier, contracts.escrow],
            "fromBlock": format!("{first:#x}"), "toBlock": format!("{last:#x}")
        }]),
    )?;
    let mut calls = vec![];
    for log in logs.as_array().context("expected logs")? {
        if log["removed"].as_bool().context("expected removal flag")? {
            continue;
        }
        let call = Call {
            hash: fixed(&log["transactionHash"], 32)?,
            block_hash: fixed(&log["blockHash"], 32)?,
            block: number(&log["blockNumber"])?,
            index: number(&log["transactionIndex"])?,
        };
        ensure!(
            (first..=last).contains(&call.block)
                && (call.block != last || call.block_hash == head_hash)
                && contracts.contains(&fixed(&log["address"], 20)?),
            "log outside requested snapshot"
        );
        calls.push(call);
    }
    calls.sort_unstable_by_key(|call| Reverse((call.block, call.index)));

    // Multiple events per call consume one slot. Reuse both direct and
    // forwarded classifications only on the same fork and deployment.
    let mut known = HashMap::new();
    let mut rejected = HashSet::new();
    if let Some(old) = previous.filter(|p| p.contracts == contracts && p.chain_id == network) {
        known.extend(
            old.transactions
                .into_iter()
                .map(|row| (row.hash.clone(), row)),
        );
        rejected.extend(ignored.lines().take(MAX_IGNORED));
    }
    let mut transactions = vec![];
    let mut skipped = vec![];
    let mut stamps = HashMap::new();
    let mut seen = HashSet::new();
    let mut misses = 0;
    let mut partial = false;
    for call in calls {
        if transactions.len() == MAX_ROWS {
            break;
        }
        if !seen.insert(call.hash.clone()) {
            continue;
        }
        if let Some(row) = known
            .remove(&call.hash)
            .filter(|row| row.block_hash == call.block_hash && row.block == call.block)
        {
            transactions.push(row);
            continue;
        }
        let key = format!("{}/{}", call.hash, call.block_hash);
        if !rejected.contains(key.as_str()) {
            if misses == MAX_MISSES {
                // The receipt budget applies only to new reads. A burst
                // of forwarded calls must not displace older confirmed rows.
                partial = true;
                continue;
            }
            misses += 1;
            if let Some(row) = call.fetch(rpc, &contracts, &mut stamps)? {
                transactions.push(row);
                continue;
            }
        }
        if skipped.len() < MAX_IGNORED {
            skipped.push(key);
        }
    }
    ensure!(
        fixed(&block(rpc, last)?["hash"], 32)? == head_hash,
        "head changed during scan"
    );
    let observed = now()?;
    fresh(&head, observed)?;
    Ok((
        Feed {
            chain_id: network,
            head: last,
            first,
            safe,
            observed,
            partial,
            contracts,
            transactions,
        },
        skipped.join("\n"),
    ))
}

fn refresh(
    rpc: &mut Rpc<'_>,
    now: impl Fn() -> Result<u64>,
    vault: &Value,
    lease: &Value,
    path: &Path,
) -> Result<Feed> {
    let cache = path.with_extension("ignored");
    let previous = path
        .try_exists()?
        .then(|| -> Result<Feed> { Ok(serde_json::from_reader(File::open(path)?)?) })
        .transpose()?;
    let ignored = if cache.try_exists()? {
        fs::read_to_string(&cache)?
    } else {
        String::new()
    };
    let (feed, skipped) = snapshot(NETWORK, rpc, now, vault, lease, previous, &ignored)?;
    let bytes = serde_json::to_vec(&feed)?;
    ensure!(bytes.len() <= 256 * 1024, "activity exceeds gateway limit");
    // A different service account reads the public snapshot. Keep the
    // forwarded-call cache private using the host's usual atomic writer.
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(&bytes)?;
    tmp.as_file()
        .set_permissions(Permissions::from_mode(0o644))?;
    tmp.as_file().sync_all()?;
    tmp.persist(path).map_err(|e| e.error)?;
    File::open(dir)?.sync_all()?;
    atomic_write(
        &dir.join(cache.file_name().context("missing cache file")?),
        skipped.as_bytes(),
    )?;
    Ok(feed)
}

// Isolated operator rehearsal. Never write an Anvil view into the public
// feed. Use the local chain clock so a simulated lease expiry can be read.
fn anvil_snapshot(port: u16, vault: &Path, lease: &Path) -> Result<()> {
    let endpoint = format!("http://127.0.0.1:{port}");
    let client = ureq::AgentBuilder::new()
        .redirects(0)
        .timeout(std::time::Duration::from_secs(15))
        .build();
    let mut rpc = |method: &str, params: Value| -> Result<Value> {
        let response = client
            .post(&endpoint)
            .set("Content-Type", "application/json")
            .send_string(
                &json!({"jsonrpc":"2.0","method":method,"id":1,"params":params}).to_string(),
            )?;
        let reply: Value = serde_json::from_reader(response.into_reader())?;
        reply.get("result").cloned().context("no local RPC result")
    };
    let version = rpc("web3_clientVersion", json!([]))?;
    ensure!(
        version
            .as_str()
            .is_some_and(|v| v.to_lowercase().starts_with("anvil")),
        "expected Anvil"
    );
    let now = number(&rpc("eth_getBlockByNumber", json!(["latest", false]))?["timestamp"])?;
    let (feed, _) = snapshot(
        31337,
        &mut rpc,
        || Ok(now),
        &serde_json::from_reader(File::open(vault)?)?,
        &serde_json::from_reader(File::open(lease)?)?,
        None,
        "",
    )?;
    println!("{}", serde_json::to_string(&feed)?);
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<PathBuf> = env::args_os().skip(1).map(PathBuf::from).collect();
    if let [flag, port, vault, lease] = args.as_slice() {
        ensure!(
            flag.as_os_str() == "--local-anvil",
            "expected --local-anvil PORT VAULT LEASE"
        );
        return anvil_snapshot(
            port.to_str().context("expected numeric port")?.parse()?,
            vault,
            lease,
        );
    }
    let [vault, lease, path] = args.as_slice() else {
        bail!("usage: eth-activity ethereum-deployment.json inference-deployment.json feed.json");
    };
    let feed = refresh(
        &mut read_sepolia,
        || Ok(SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs()),
        &serde_json::from_reader(File::open(vault)?)?,
        &serde_json::from_reader(File::open(lease)?)?,
        path,
    )?;
    println!(
        "Sepolia block {} · {} recent calls",
        feed.head,
        feed.transactions.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const RECORDED: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/sepolia");

    fn source(path: &str) -> Value {
        serde_json::from_reader(File::open(format!("{RECORDED}/{path}")).unwrap()).unwrap()
    }

    // Replay the checked-in transaction archive with caller-controlled
    // responses. No network access or fabricated authority.
    struct Archive {
        headers: HashMap<String, Value>,
        receipts: HashMap<String, Value>,
        txs: HashMap<String, Value>,
        head: Value,
        reads: usize,
    }

    fn header(n: u64, hash: &Value, time: u64) -> Value {
        json!({"number": format!("{n:#x}"), "hash": hash, "timestamp":format!("{time:#x}")})
    }

    impl Archive {
        fn load() -> Self {
            let mut headers = HashMap::new();
            for file in ["ethereum-deployment.json", "inference-deployment.json"] {
                let m = source(file);
                let n = m["deploymentBlock"].as_u64().unwrap();
                headers.insert(format!("{n:#x}"), header(n, &m["deploymentHash"], 0));
            }
            let mut receipts = HashMap::new();
            let mut txs = HashMap::new();
            let mut head = Value::Null;
            for step in source("proofs/sepolia.json")["steps"].as_array().unwrap() {
                let receipt = source(step["receiptUrl"].as_str().unwrap());
                let input =
                    fs::read(format!("{RECORDED}{}", step["calldataUrl"].as_str().unwrap())).unwrap();
                let hash = step["tx"].as_str().unwrap();
                let value = step["valueWei"].as_str().unwrap().parse::<u64>().unwrap();
                txs.insert(hash.into(), json!({
                    "hash":hash, "from":step["from"], "to":step["to"], "input":encode(&input),
                    "blockHash":step["blockHash"], "blockNumber":receipt["blockNumber"],
                    "transactionIndex":receipt["transactionIndex"], "value":format!("{value:#x}"),
                }));
                let n = step["block"].as_u64().unwrap();
                head = header(n, &step["blockHash"], step["timestamp"].as_u64().unwrap());
                headers.insert(format!("{n:#x}"), head.clone());
                receipts.insert(hash.into(), receipt);
            }
            Self {
                headers,
                receipts,
                txs,
                head,
                reads: 0,
            }
        }

        fn reply(&mut self, method: &str, p: Value) -> Result<Value> {
            let arg = p[0].as_str().unwrap_or("");
            Ok(match method {
                "eth_chainId" => json!(format!("{NETWORK:#x}")),
                "eth_getBlockByNumber" => match arg {
                    "latest" => self.head.clone(),
                    "safe" => Value::Null,
                    _ => self.headers[arg].clone(),
                },
                "eth_getLogs" => {
                    let rows: Vec<_> = self
                        .receipts
                        .values()
                        .flat_map(|r| r["logs"].as_array().unwrap())
                        .filter(|log| {
                            p[0]["address"]
                                .as_array()
                                .unwrap()
                                .contains(&log["address"])
                        })
                        .collect();
                    json!(rows)
                }
                "eth_getTransactionReceipt" => {
                    self.reads += 1;
                    self.receipts[arg].clone()
                }
                "eth_getTransactionByHash" => self.txs[arg].clone(),
                _ => panic!("{method}"),
            })
        }

        fn run(&mut self, path: &Path) -> Result<Feed> {
            let now = number(&self.head["timestamp"])?;
            refresh(
                &mut |method, p| self.reply(method, p),
                || Ok(now),
                &source("ethereum-deployment.json"),
                &source("inference-deployment.json"),
                path,
            )
        }
    }

    #[test]
    fn recorded_sepolia_calls_replay_cold_without_refetch() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("feed.json");
        let mut first = Archive::load();
        let feed = first.run(&path)?;
        assert_eq!(first.reads, 5);
        assert_eq!(
            feed.transactions
                .iter()
                .map(|r| r.detail.name.as_str())
                .collect::<Vec<_>>(),
            [
                "Withdraw",
                "Withdraw",
                "Publish root",
                "Transfer",
                "Deposit"
            ]
        );
        assert_eq!(feed.transactions[0].detail.paid_wei.as_deref(), Some("50"));
        assert_eq!(feed.transactions[1].detail.paid_wei.as_deref(), Some("150"));
        assert!(feed.transactions[3].detail.paid_wei.is_none());
        assert_eq!(feed.transactions[4].value, "200");
        let public = fs::read(&path)?;
        for (row, step) in feed
            .transactions
            .iter()
            .rev()
            .zip(source("proofs/sepolia.json")["steps"].as_array().unwrap())
        {
            assert_eq!(step["feeWei"], row.fee);
            assert_eq!(step["calldataBytes"], row.data_bytes);
            assert_eq!(step["timestamp"], row.time);
        }
        assert_eq!(path.metadata()?.permissions().mode() & 0o777, 0o644);
        assert_eq!(
            path.with_extension("ignored")
                .metadata()?
                .permissions()
                .mode()
                & 0o777,
            0o600
        );
        let mut cold = Archive::load();
        cold.run(&path)?;
        assert_eq!(cold.reads, 0);
        assert_eq!(fs::read(&path)?, public);

        // Even a fully cached scan must recheck its head before replacing
        // the good public file.
        let last = cold.head["number"].as_str().unwrap();
        cold.headers.get_mut(last).unwrap()["hash"] = json!(encode(&[7; 32]));
        assert!(cold
            .run(&path)
            .err()
            .unwrap()
            .to_string()
            .contains("head changed"));
        assert_eq!(fs::read(&path)?, public);
        Ok(())
    }

    #[test]
    fn a_reincluded_transaction_requires_a_new_receipt() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("feed.json");
        let mut archive = Archive::load();
        let first = archive.run(&path)?;
        let old_public = fs::read(&path)?;
        let hash = &first.transactions[3].hash;
        let changed = json!(encode(&[9; 32]));
        let receipt = archive.receipts.get_mut(hash).unwrap();
        for log in receipt["logs"].as_array_mut().unwrap() {
            log["blockHash"] = changed.clone();
        }
        // A changed inclusion paired with a still-cached receipt is incoherent.
        assert!(archive
            .run(&path)
            .err()
            .unwrap()
            .to_string()
            .contains("transaction placement"));
        assert_eq!(archive.reads, 6);
        assert_eq!(fs::read(&path)?, old_public);
        let number = format!("{:#x}", first.transactions[3].block);
        archive.headers.get_mut(&number).unwrap()["hash"] = changed.clone();
        archive.txs.get_mut(hash).unwrap()["blockHash"] = changed.clone();
        archive.receipts.get_mut(hash).unwrap()["blockHash"] = changed.clone();
        let new = archive.run(&path)?;
        assert_eq!(archive.reads, 7);
        assert_eq!(changed, new.transactions[3].block_hash);
        Ok(())
    }

    #[test]
    fn reject_wrong_receipt_and_transaction_even_on_success() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("feed.json");
        let mut archive = Archive::load();
        let hash = source("proofs/sepolia.json")["steps"][3]["tx"]
            .as_str()
            .unwrap()
            .to_string();
        let tx = archive.txs.get_mut(&hash).unwrap();
        tx["from"] = json!(encode(&[8; 20]));
        assert!(archive
            .run(&path)
            .err()
            .unwrap()
            .to_string()
            .contains("parties disagree"));
        archive.receipts.get_mut(&hash).unwrap()["blockHash"] = json!(encode(&[9; 32]));
        assert!(archive
            .run(&path)
            .err()
            .unwrap()
            .to_string()
            .contains("transaction placement"));
        assert!(!path.exists());
        Ok(())
    }

    #[test]
    fn forwarded_call_cache_is_bounded_and_fork_sensitive() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("feed.json");
        let mut a = Archive::load();
        let old = source("proofs/sepolia.json")["steps"][0]["tx"].clone();
        a.receipts.retain(|hash, _| old == hash.as_str());
        assert_eq!(a.run(&path)?.transactions.len(), 1);
        a.reads = 0;
        let n = a.head["number"].as_str().unwrap().to_owned();
        for (fork, counts) in [
            (1, vec![(24, true), (27, false), (27, false)]),
            (2, vec![(51, true)]),
        ] {
            let block_hash = encode(&[fork; 32]);
            a.head["hash"] = json!(block_hash);
            a.headers.insert(n.clone(), a.head.clone());
            for i in 0..27 {
                let hash = encode(&[i; 32]);
                let log = json!({"transactionHash":hash,"blockNumber":n,"blockHash":block_hash,
                    "transactionIndex":format!("{i:#x}"), "removed":false,
                    "address":source("ethereum-deployment.json")["vault"]});
                let mut receipt = log.clone();
                receipt["status"] = json!("0x1");
                receipt["to"] = json!(encode(&[3; 20]));
                receipt["logs"] = json!([log, log]);
                a.receipts.insert(hash, receipt);
            }
            for (expected, partial) in counts {
                let feed = a.run(&path)?;
                assert_eq!(feed.transactions.len(), 1);
                assert_eq!(old, feed.transactions[0].hash);
                assert_eq!(feed.partial, partial);
                assert_eq!(a.reads, expected);
            }
        }
        Ok(())
    }

    #[test]
    fn lease_events_bind_the_channel_issuer_and_full_uint256_amount() -> Result<()> {
        let c = Contracts {
            vault: encode(&[1; 20]),
            verifier: encode(&[2; 20]),
            escrow: encode(&[3; 20]),
        };
        let channel = encode(&[4; 32]);
        let event = |signature: &str, body: &str| {
            json!({"topics":[encode(&keccak(signature.as_bytes())),channel],
            "data":format!("0x{body}"),"address":c.escrow,"removed":false})
        };
        let parse = |log| describe(&c, &c.escrow, "0x00000000", &[log]);
        let mut open = event(
            "Opened(bytes32,address,uint64,uint64)",
            &format!("{:064x}{:064x}", 8, 123),
        );
        open["topics"]
            .as_array_mut()
            .unwrap()
            .push(json!(encode(&[0; 32])));
        let d = parse(open)?.unwrap();
        assert_eq!(d.name, "Open lease");
        assert_eq!(d.ticks, Some(8));
        assert!(d.paid_wei.is_none());
        let mut collect = event(
            "Collected(bytes32,uint64,uint256)",
            &format!("{:064x}{:064x}", 4, 4_000_000_000_000_u64),
        );
        let d = parse(collect.clone())?.unwrap();
        assert_eq!(d.name, "Collect");
        assert_eq!(d.channel.as_deref(), Some(channel.as_str()));
        assert_eq!(d.ticks, Some(4));
        assert_eq!(d.paid_wei.as_deref(), Some("4000000000000"));
        collect["data"] = json!(encode(&[1; 32]));
        assert!(parse(collect.clone()).is_err());
        collect["address"] = json!(c.vault);
        assert!(parse(collect)?.is_none());
        let refund = event("Refunded(bytes32,uint256)", &"f".repeat(64));
        let d = parse(refund)?.unwrap();
        assert_eq!(d.name, "Refund");
        assert_eq!(
            d.paid_wei.as_deref(),
            Some("115792089237316195423570985008687907853269984665640564039457584007913129639935")
        );
        assert!(d.ticks.is_none());
        Ok(())
    }
}
