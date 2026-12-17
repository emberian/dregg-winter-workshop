//! Unsigned InferenceLease deployment plan and the public deployment record.
//!
//! `deployment plan CHAIN DEPLOYER NONCE WORKER WEI_PER_TICK FRESH_PLAN.json` links the
//! Lean-emitted P12 kernel (`evm/artifacts/Zku1SemVmVerifier.init.bin`) and the escrow
//! (`evm/script/InferenceLease.sol` with the pinned worker owner and model), deploys both
//! on a fresh loopback Anvil impersonating the deployer, and records addresses, runtime
//! hashes and local gas. Nothing is signed.
//! `deployment verify PLAN.json RPC_URL ESCROW_TX FRESH_RECORD.json` rebuilds the plan, then
//! reads the target chain through `curl` with read-only methods: the escrow creation
//! transaction, both runtimes and the five escrow terms at the receipt block. It writes the
//! record the wallet serves as `inference-deployment.json`.
use super::local_chain::{artifacts, Chain};
use anyhow::{bail, ensure, Context as _, Result};
use dreggference_lease::eth::{encode, keccak, pad, qty, word, Address, Word};
use serde_json::{json, Map, Value};
use std::{fs, io::Write as _, process::Command};

const NETWORKS: [u64; 2] = [31337, 11155111];
const PINS: &str = include_str!("../../../../web/src/flows/service-pins.json");

fn hex_bytes(value: &Value) -> Result<Vec<u8>> {
    Ok(hex::decode(
        value.as_str().and_then(|s| s.strip_prefix("0x")).context("expected 0x hex")?,
    )?)
}

fn address(text: &str) -> Result<Address> {
    let raw = hex_bytes(&json!(text.to_ascii_lowercase()))?;
    let out: Address = raw.try_into().map_err(|_| anyhow::anyhow!("expected a 20-byte address"))?;
    ensure!(out != [0; 20], "zero address");
    Ok(out)
}

fn create(sender: &Address, nonce: u64) -> Address {
    // RLP([sender, nonce]) for nonces below 2^56.
    let mut rlp = vec![0x94];
    rlp.extend_from_slice(sender);
    match nonce {
        0 => rlp.push(0x80),
        1..=127 => rlp.push(nonce as u8),
        _ => {
            let bytes = nonce.to_be_bytes();
            let first = bytes.iter().position(|&b| b != 0).unwrap();
            rlp.push(0x80 + (8 - first) as u8);
            rlp.extend_from_slice(&bytes[first..]);
        }
    }
    let mut out = vec![0xc0 + rlp.len() as u8];
    out.extend(rlp);
    keccak(&out)[12..].try_into().unwrap()
}

fn selector(signature: &str) -> [u8; 4] {
    keccak(signature.as_bytes())[..4].try_into().unwrap()
}

fn pinned(name: &str) -> Result<Word> {
    let pins: Value = serde_json::from_str(PINS)?;
    let mut out = [0; 32];
    hex::decode_to_slice(pins[name].as_str().context("service pin")?, &mut out)?;
    Ok(out)
}

/// Deploy both programs on a fresh loopback Anvil exactly as the target chain would see them.
fn plan(chain: u64, deployer: Address, nonce: u64, worker: Address, price: u128) -> Result<Value> {
    ensure!(NETWORKS.contains(&chain), "unsupported chain");
    ensure!(deployer != worker && price > 0, "check worker independence and price");
    let (lease, kernel) = artifacts()?;
    let (owner, model) = (pinned("worker_owner")?, pinned("model_sha256")?);
    let (p12, escrow) = (create(&deployer, nonce), create(&deployer, nonce + 1));
    let mut init = lease;
    for arg in [pad(&p12), pad(&worker), owner, model, word(price)] {
        init.extend_from_slice(&arg);
    }
    let local = Chain::new()?;
    let from = encode(&deployer);
    local.call("anvil_setChainId", json!([chain]))?;
    local.call("anvil_impersonateAccount", json!([from]))?;
    local.call("anvil_setBalance", json!([from, "0xde0b6b3a7640000"]))?;
    local.call("anvil_setNonce", json!([from, format!("{nonce:#x}")]))?;
    let (mut contracts, mut txs, mut total, mut limit) = (vec![], vec![], 0u128, 0u128);
    for (i, (name, target, data)) in [("p12", p12, kernel), ("escrow", escrow, init)].into_iter().enumerate() {
        let tx = json!({"from":from,"nonce":format!("{:#x}", nonce + i as u64),"data":encode(&data),"gas":"0x1000000"});
        let hash = local.call("eth_sendTransaction", json!([tx]))?;
        let receipt = local.receipt(&hash)?;
        ensure!(
            receipt["contractAddress"].as_str().map(str::to_ascii_lowercase) == Some(encode(&target)),
            "{name} deployment failed"
        );
        let code = hex_bytes(&local.call("eth_getCode", json!([encode(&target), "latest"]))?)?;
        let pin = json!({"name":name,"address":encode(&target),"runtimeHash":encode(&keccak(&code))});
        let used = qty(&receipt["gasUsed"])?;
        let mut entry = pin.clone();
        let fields = entry.as_object_mut().unwrap();
        fields.insert("nonce".into(), json!(nonce + i as u64));
        fields.insert("data".into(), json!(encode(&data)));
        fields.insert("gasUsed".into(), json!(used));
        fields.insert("gas".into(), json!(used * 6 / 5 + 25000));
        total += used;
        limit += used * 6 / 5 + 25000;
        contracts.push(pin);
        txs.push(entry);
    }
    Ok(json!({
        "chainId":chain, "deployer":encode(&deployer), "nonce":nonce, "worker":encode(&worker),
        "workerOwner":encode(&owner), "weiPerTick":price.to_string(), "modelSha256":encode(&model),
        "p12":encode(&p12), "escrow":encode(&escrow), "contracts":contracts, "txs":txs,
        "totalGas":total, "totalGasLimit":limit
    }))
}

/// Deployment bytes and terms, without the local gas schedule.
fn terms(plan: &Value) -> Value {
    let mut out = plan.clone();
    let fields = out.as_object_mut().unwrap();
    fields.shift_remove("totalGas");
    fields.shift_remove("totalGasLimit");
    if let Some(Value::Array(txs)) = fields.get_mut("txs") {
        for tx in txs {
            let tx = tx.as_object_mut().unwrap();
            tx.shift_remove("gas");
            tx.shift_remove("gasUsed");
        }
    }
    out
}

/// Read-only JSON-RPC against a public endpoint. `eth::rpc` serves loopback only.
fn read(url: &str, method: &str, params: Value) -> Result<Value> {
    ensure!(
        matches!(
            method,
            "eth_chainId" | "eth_call" | "eth_getBlockByNumber" | "eth_getCode"
                | "eth_getTransactionReceipt" | "eth_getTransactionByHash"
        ),
        "{method} is not a read"
    );
    let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}).to_string();
    let out = Command::new("curl")
        .args(["-qfsS", "--retry", "2", "--max-time", "15", "--proto", "=http,https"])
        .args(["-H", "Content-Type: application/json", "-d", &body, "--url", url])
        .output()?;
    ensure!(out.status.success(), "{method}: curl {}", out.status);
    let mut reply: Value = serde_json::from_slice(&out.stdout)?;
    match reply.get_mut("result") {
        Some(result) => Ok(result.take()),
        None => bail!("{method} failed: {}", reply["error"]),
    }
}

fn verify(plan: &Value, url: &str, tx_hash: &str) -> Result<Value> {
    let chain = plan["chainId"].as_u64().context("plan chainId")?;
    ensure!(qty(&read(url, "eth_chainId", json!([]))?)? == chain as u128, "unexpected deployment chain");
    let creation = plan["txs"].as_array().and_then(|t| t.last()).context("plan transactions")?;
    let receipt = read(url, "eth_getTransactionReceipt", json!([tx_hash]))?;
    ensure!(
        receipt["transactionHash"] == json!(tx_hash)
            && receipt["status"] == json!("0x1")
            && receipt["contractAddress"].as_str().map(str::to_ascii_lowercase).as_deref()
                == plan["escrow"].as_str(),
        "failed or missing escrow"
    );
    let tx = read(url, "eth_getTransactionByHash", json!([tx_hash]))?;
    ensure!(
        tx["to"].is_null()
            && tx["from"].as_str().map(str::to_ascii_lowercase).as_deref() == plan["deployer"].as_str()
            && tx["input"] == creation["data"]
            && qty(&tx["value"])? == 0
            && qty(&tx["nonce"])? == creation["nonce"].as_u64().context("nonce")? as u128
            && tx["blockHash"] == receipt["blockHash"],
        "unexpected escrow deployment"
    );
    let block = receipt["blockNumber"].clone();
    for pin in plan["contracts"].as_array().context("plan contracts")? {
        let code = hex_bytes(&read(url, "eth_getCode", json!([pin["address"], block]))?)?;
        ensure!(json!(encode(&keccak(&code))) == pin["runtimeHash"], "{} runtime mismatch", pin["name"]);
    }
    for name in ["worker", "workerOwner", "weiPerTick", "p12", "modelSha256"] {
        let expected: Word = if name == "weiPerTick" {
            word(plan[name].as_str().context("price")?.parse()?)
        } else {
            let raw = hex_bytes(&plan[name])?;
            let mut w = [0; 32];
            w[32 - raw.len()..].copy_from_slice(&raw);
            w
        };
        let call = json!({"to":plan["escrow"],"data":encode(&selector(&format!("{name}()")))});
        ensure!(hex_bytes(&read(url, "eth_call", json!([call, block]))?)? == expected, "{name} mismatch");
    }
    ensure!(
        read(url, "eth_getBlockByNumber", json!([block, false]))?["hash"] == receipt["blockHash"],
        "block changed"
    );
    let mut record = Map::new();
    record.insert("deploymentTx".into(), json!(tx_hash));
    record.insert("deploymentBlock".into(), json!(qty(&block)? as u64));
    record.insert("deploymentHash".into(), receipt["blockHash"].clone());
    for (k, v) in plan.as_object().context("plan object")? {
        if !matches!(k.as_str(), "txs" | "totalGas" | "totalGasLimit") {
            record.insert(k.clone(), v.clone());
        }
    }
    Ok(Value::Object(record))
}

pub fn main(args: &[String]) -> Result<()> {
    let args = args.iter().map(String::as_str).collect::<Vec<_>>();
    let (value, output) = match args.as_slice() {
        ["plan", chain, deployer, nonce, worker, price, output] => (
            plan(chain.parse()?, address(deployer)?, nonce.parse()?, address(worker)?, price.parse()?)?,
            *output,
        ),
        ["verify", file, url, tx, output] => {
            let plan: Value = serde_json::from_slice(&fs::read(file)?)?;
            let tx = tx.to_ascii_lowercase();
            ensure!(tx.len() == 66 && hex_bytes(&json!(tx)).is_ok(), "invalid deployment hash");
            let rebuilt = self::plan(
                plan["chainId"].as_u64().context("chainId")?,
                address(plan["deployer"].as_str().context("deployer")?)?,
                plan["nonce"].as_u64().context("nonce")?,
                address(plan["worker"].as_str().context("worker")?)?,
                plan["weiPerTick"].as_str().context("weiPerTick")?.parse()?,
            )?;
            ensure!(terms(&plan) == terms(&rebuilt), "plan differs from a fresh rehearsal");
            (verify(&rebuilt, url, &tx)?, *output)
        }
        _ => bail!(
            "deployment plan CHAIN DEPLOYER NONCE WORKER WEI_PER_TICK FRESH_PLAN.json | \
             deployment verify PLAN.json RPC_URL ESCROW_TX FRESH_RECORD.json"
        ),
    };
    let mut bytes = serde_json::to_vec_pretty(&value)?;
    bytes.push(b'\n');
    fs::File::create_new(output)?.write_all(&bytes)?;
    Ok(())
}
