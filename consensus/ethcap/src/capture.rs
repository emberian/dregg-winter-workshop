//! Recording a block from public endpoints.
//!
//! The touched set comes from execution: the node behind the trace endpoint re-executes the
//! block with geth's `prestateTracer`, which names every account and slot each transaction
//! reads or writes. The block's system operations are not transactions and are added by the
//! rules that define them: the beacon roots contract (EIP-4788) and the history contract
//! (EIP-2935) at the slots the block writes, the request contracts (EIP-7002, EIP-7251) at
//! their counters and queue pointers, the system address, the fee recipient and every
//! withdrawal recipient. The replay (`evm-block-replay` in dreggference/lean) reports anything
//! the execution reaches beyond the set.

use crate::block::{fork_at, header_rlp, Receipt, Withdrawal};
use crate::recording::{self, empty_code_hash, write_codes, write_nodes, Account, Touched};
use crate::rpc::Rpc;
use crate::trie::{collapsed_sibling, h256, hex, keccak, unhex, Nodes, H256};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const BEACON_ROOTS: &str = "0x000f3df6d732807ef1319fb7b8bb8522d0beac02";
pub const HISTORY_STORAGE: &str = "0x0000f90827f1c53a10cb7a02335b175320002935";
pub const WITHDRAWAL_REQUESTS: &str = "0x00000961ef480eb55e80d19ad83579a64c007002";
pub const CONSOLIDATION_REQUESTS: &str = "0x0000bbddc7ce488642fb579f8b00f3a590007251";
pub const SYSTEM_ADDRESS: &str = "0xfffffffffffffffffffffffffffffffffffffffe";

fn qty(n: u64) -> Value {
    Value::String(format!("0x{n:x}"))
}

fn num(v: &Value, k: &str) -> Result<u64, String> {
    let s = v.get(k).and_then(Value::as_str).ok_or_else(|| format!("lacks {k}"))?;
    u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|e| format!("{k}: {e}"))
}

fn addr(s: &str) -> Result<[u8; 20], String> {
    unhex(s)?.as_slice().try_into().map_err(|_| format!("not an address: {s}"))
}

fn slot(n: u64) -> H256 {
    let mut s = [0u8; 32];
    s[24..].copy_from_slice(&n.to_be_bytes());
    s
}

/// Insert the nodes of a proof (hex RLP strings) into `nodes`.
fn take_proof(nodes: &mut Nodes, proof: &Value) -> Result<(), String> {
    for p in proof.as_array().ok_or("proof is not an array")? {
        nodes.insert(unhex(p.as_str().ok_or("proof node is not a string")?)?);
    }
    Ok(())
}

pub fn record(
    endpoint: &str,
    code_endpoint: &str,
    trace_endpoint: &str,
    proof_endpoints: &[String],
    block: Option<u64>,
    extra: &[([u8; 20], Option<H256>)],
    out: &Path,
) -> Result<u64, String> {
    let mut rpc = Rpc::new(endpoint);
    let mut tracer = Rpc::new(trace_endpoint);
    let mut coder = Rpc::new(code_endpoint);
    let head = u64::from_str_radix(rpc.call("eth_blockNumber", json!([]))?.as_str().ok_or("blockNumber")?.trim_start_matches("0x"), 16)
        .map_err(|e| e.to_string())?;
    // A few blocks behind the head, so the block is settled and N-1 is inside the proof window.
    let n = block.unwrap_or(head - 3);
    eprintln!("head {head}, recording {n}");

    // Headers N-256..=N.
    let calls: Vec<(String, Value)> =
        (n - recording::HISTORY..=n).map(|b| ("eth_getBlockByNumber".to_string(), json!([qty(b), false]))).collect();
    let hjson = rpc.batch(&calls, 32)?;
    let mut headers = Vec::new();
    for h in &hjson {
        let enc = header_rlp(h)?;
        let want = h256(h.get("hash").and_then(Value::as_str).ok_or("header without hash")?)?;
        if keccak(&enc) != want {
            return Err(format!("header {} does not encode to its hash", num(h, "number")?));
        }
        headers.push(enc);
    }
    let nj = hjson.last().unwrap();
    let hash = h256(nj["hash"].as_str().unwrap())?;
    let timestamp = num(nj, "timestamp")?;
    let fork = fork_at(timestamp)?;
    let miner = addr(nj["miner"].as_str().ok_or("no miner")?)?;
    eprintln!("block {n} {} fork {fork}", hex(&hash));

    // Transactions, receipts, withdrawals.
    let tx_hashes = nj["transactions"].as_array().ok_or("no transactions")?;
    let calls: Vec<(String, Value)> = (0..tx_hashes.len())
        .map(|i| ("eth_getRawTransactionByBlockNumberAndIndex".to_string(), json!([qty(n), qty(i as u64)])))
        .collect();
    let raw = rpc.batch(&calls, 50)?;
    let mut txs = Vec::new();
    for (i, r) in raw.iter().enumerate() {
        let t = unhex(r.as_str().ok_or("raw transaction is not a string")?)?;
        if hex(&keccak(&t)) != tx_hashes[i].as_str().unwrap_or("") {
            return Err(format!("transaction {i} does not hash to the block's hash for it"));
        }
        txs.push(t);
    }
    let rj = rpc.call("eth_getBlockReceipts", json!([qty(n)]))?;
    let receipts: Vec<Receipt> = rj.as_array().ok_or("receipts")?.iter().map(Receipt::from_json).collect::<Result<_, _>>()?;
    let withdrawals: Vec<Withdrawal> = nj["withdrawals"]
        .as_array()
        .ok_or("no withdrawals")?
        .iter()
        .map(Withdrawal::from_json)
        .collect::<Result<_, _>>()?;

    // The touched set.
    let mut touched: BTreeMap<[u8; 20], BTreeSet<H256>> = BTreeMap::new();
    let traces = tracer.call("debug_traceBlockByNumber", json!([qty(n), {"tracer": "prestateTracer"}]))?;
    let traces = traces.as_array().ok_or("traces")?;
    if traces.len() != txs.len() {
        return Err(format!("{} traces for {} transactions", traces.len(), txs.len()));
    }
    for t in traces {
        let res = t.get("result").and_then(Value::as_object).ok_or("trace without result")?;
        for (a, acc) in res {
            let e = touched.entry(addr(a)?).or_default();
            if let Some(st) = acc.get("storage").and_then(Value::as_object) {
                for k in st.keys() {
                    e.insert(h256(k)?);
                }
            }
        }
    }
    let ts = timestamp % 8191;
    touched.entry(addr(BEACON_ROOTS)?).or_default().extend([slot(ts), slot(ts + 8191)]);
    touched.entry(addr(HISTORY_STORAGE)?).or_default().insert(slot((n - 1) % 8191));
    for c in [WITHDRAWAL_REQUESTS, CONSOLIDATION_REQUESTS] {
        touched.entry(addr(c)?).or_default().extend((0..4).map(slot));
    }
    touched.entry(addr(SYSTEM_ADDRESS)?).or_default();
    touched.entry(miner).or_default();
    for w in &withdrawals {
        touched.entry(w.address.as_slice().try_into().unwrap()).or_default();
    }
    // What a replay of this block reached beyond an earlier recording of it (`evm-block-replay
    // --missing`): Jaune's execution names these, so they belong to the touched set.
    for (a, s) in extra {
        let e = touched.entry(*a).or_default();
        if let Some(s) = s {
            e.insert(*s);
        }
    }
    let touched: Vec<Touched> = touched.into_iter().map(|(address, slots)| Touched { address, slots }).collect();
    let nslots: usize = touched.iter().map(|t| t.slots.len()).sum();
    eprintln!("touched: {} accounts, {} slots", touched.len(), nslots);

    // Proofs at N-1 and at N.
    let mut pre = Nodes::default();
    let mut post = Nodes::default();
    for (b, set) in [(n - 1, &mut pre), (n, &mut post)] {
        let calls: Vec<(String, Value)> = touched
            .iter()
            .map(|t| {
                let keys: Vec<String> = t.slots.iter().map(|s| hex(s)).collect();
                ("eth_getProof".to_string(), json!([hex(&t.address), keys, qty(b)]))
            })
            .collect();
        for p in crate::rpc::fan_out(proof_endpoints, &calls, 3)? {
            take_proof(set, &p["accountProof"])?;
            for sp in p["storageProof"].as_array().ok_or("storageProof")? {
                take_proof(set, &sp["proof"])?;
            }
        }
    }
    let pre_root = h256(hjson[hjson.len() - 2]["stateRoot"].as_str().unwrap())?;
    let post_root = h256(nj["stateRoot"].as_str().unwrap())?;

    // Deletions that collapse a branch: add the merged sibling to the pre-state nodes.
    let mut added = 0;
    for t in &touched {
        let ak = keccak(&t.address);
        let (mut ps, mut qs) = (Vec::new(), Vec::new());
        let pa = pre.get(&pre_root, &ak, &mut ps)?.map(|e| Account::decode(&e)).transpose()?;
        let qa = post.get(&post_root, &ak, &mut qs)?.map(|e| Account::decode(&e)).transpose()?;
        let mut derived = Vec::new();
        if pa.is_some() && qa.is_none() {
            derived.extend(collapsed_sibling(&pre, &ps, &qs, &ak)?);
        }
        if let (Some(pa), Some(qa)) = (&pa, &qa) {
            for s in &t.slots {
                let sk = keccak(s);
                let (mut ps, mut qs) = (Vec::new(), Vec::new());
                let pv = pre.get(&pa.storage_root, &sk, &mut ps)?;
                let qv = post.get(&qa.storage_root, &sk, &mut qs)?;
                if pv.is_some() && qv.is_none() {
                    derived.extend(collapsed_sibling(&pre, &ps, &qs, &sk)?);
                }
            }
        }
        for (h, enc) in derived {
            if !pre.map.contains_key(&h) {
                pre.map.insert(h, enc);
                added += 1;
            }
        }
    }
    eprintln!("pre nodes {} (of which {added} merged siblings of deletions), post nodes {}", pre.map.len(), post.map.len());

    // Codes at N-1.
    let mut need: BTreeMap<H256, [u8; 20]> = BTreeMap::new();
    for t in &touched {
        if let Some(e) = pre.get(&pre_root, &keccak(&t.address), &mut Vec::new())? {
            let a = Account::decode(&e)?;
            if a.code_hash != empty_code_hash() {
                need.entry(a.code_hash).or_insert(t.address);
            }
        }
    }
    let calls: Vec<(String, Value)> =
        need.values().map(|a| ("eth_getCode".to_string(), json!([hex(a), qty(n - 1)]))).collect();
    let mut codes = BTreeMap::new();
    for (c, h) in coder.batch(&calls, 20)?.iter().zip(need.keys()) {
        let code = unhex(c.as_str().ok_or("code is not a string")?)?;
        if keccak(&code) != *h {
            return Err(format!("code for {} does not hash to it", hex(h)));
        }
        codes.insert(*h, code);
    }

    let dir = out.join(n.to_string());
    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let provenance = format!(
        "Ethereum mainnet block {n}, recorded at head {head}: headers, raw transactions, receipts and withdrawals from {endpoint} (eth_getBlockByNumber, eth_getRawTransactionByBlockNumberAndIndex, eth_getBlockReceipts); code at {} from {code_endpoint} (eth_getCode); proofs at {} and {n} (eth_getProof) from {}; touched set from {trace_endpoint} debug_traceBlockByNumber prestateTracer plus the block's system accounts{}",
        n - 1,
        n - 1,
        proof_endpoints.join(", "),
        if extra.is_empty() { String::new() } else { format!(" and the {} accounts and slots Jaune's replay of the block reached beyond them (evm-block-replay --missing)", extra.len()) }
    );
    let bj = recording::block_json(n, &hash, fork, &provenance, &headers, &txs, &withdrawals, &receipts, &touched);
    let text = serde_json::to_string_pretty(&bj).map_err(|e| e.to_string())? + "\n";
    fs::write(dir.join("block.json"), text).map_err(|e| e.to_string())?;
    post.map.retain(|h, _| !pre.map.contains_key(h));
    let a = write_nodes(&dir.join("pre.nodes"), &pre)?;
    let b = write_nodes(&dir.join("post.nodes"), &post)?;
    let c = write_codes(&dir.join("codes.bin"), &codes)?;
    eprintln!("pre.nodes {a} B, post.nodes {b} B, codes.bin {c} B; {} requests", rpc.requests + tracer.requests + coder.requests);
    Ok(n)
}

/// The deployed code of the named contracts at block `n`, one JSON file each under `out`.
pub fn contracts(endpoint: &str, n: u64, extra: &[(String, String)], out: &Path) -> Result<(), String> {
    const USDC_PROXY: &str = "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48";
    // keccak256("org.zeppelinos.proxy.implementation"), the slot USDC's AdminUpgradeabilityProxy uses.
    const ZOS_IMPL_SLOT: &str = "0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3";
    let mut rpc = Rpc::new(endpoint);
    let impl_word = rpc.call("eth_getStorageAt", json!([USDC_PROXY, ZOS_IMPL_SLOT, qty(n)]))?;
    let impl_word = h256(impl_word.as_str().ok_or("implementation slot")?)?;
    let usdc_impl = hex(&impl_word[12..]);
    let named: Vec<(&str, String, String)> = vec![
        ("weth9", "0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2".into(), "WETH9".into()),
        ("usdc-proxy", USDC_PROXY.into(), "USDC, FiatTokenProxy (AdminUpgradeabilityProxy)".into()),
        (
            "usdc-impl",
            usdc_impl.clone(),
            format!("USDC's implementation: the word at {ZOS_IMPL_SLOT} of {USDC_PROXY} at block {n}"),
        ),
        ("univ2-usdc-weth", "0xb4e16d0168e52d35cacd2c6185b44281ec28c9dc".into(), "Uniswap v2 pair USDC/WETH".into()),
        ("bayc", "0xbc4ca0eda7647a8ab7c2061c2e118a18a936f13d".into(), "Bored Ape Yacht Club, an ERC-721".into()),
        ("usdt", "0xdac17f958d2ee523a2206206994597c13d831ec7".into(), "Tether USD".into()),
        ("univ3-usdc-weth-500", "0x88e6a0c2ddd26feeb64f039a2c41296fcb3f5640".into(), "Uniswap v3 pool USDC/WETH, 0.05% fee".into()),
        ("univ2-router02", "0x7a250d5630b4cf539739df2c5dacb4c659f2488d".into(), "Uniswap v2 Router02".into()),
        ("univ4-pool-manager", "0x000000000004444c5dc75cb358380d2e3de08a90".into(), "Uniswap v4 PoolManager".into()),
        ("universal-router-v4", "0x66a9893cc07d91d95644aedd05d03f95e1dba8af".into(), "Uniswap Universal Router (v4)".into()),
        ("sdai", "0x83f20f44975d03b1b09e64809b757c47f942beea".into(), "Savings Dai (sDAI), an ERC-4626 vault".into()),
    ];
    let mut named = named;
    for (name, a) in extra {
        named.push((name.as_str(), a.clone(), format!("{name}, a code that carries a large share of the recorded block's gas (evm-census)")));
    }
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    for (name, a, what) in named {
        let code = unhex(rpc.call("eth_getCode", json!([a, qty(n)]))?.as_str().ok_or("code")?)?;
        let proof = rpc.call("eth_getProof", json!([a, [], qty(n)]))?;
        let ch = h256(proof["codeHash"].as_str().ok_or("codeHash")?)?;
        if keccak(&code) != ch {
            return Err(format!("{name}: code does not hash to the account's code hash"));
        }
        let v = json!({
            "name": name,
            "address": a,
            "block": n,
            "codeHash": hex(&ch),
            "provenance": format!("{what}; eth_getCode and eth_getProof at block {n} from {endpoint}"),
            "code": hex(&code),
        });
        let text = serde_json::to_string_pretty(&v).map_err(|e| e.to_string())? + "\n";
        fs::write(out.join(format!("{name}.json")), text).map_err(|e| e.to_string())?;
        eprintln!("{name} {a}: {} bytes", code.len());
    }
    Ok(())
}

/// Offline check of the contract files: each code hashes to its recorded code hash.
pub fn verify_contracts(dir: &Path) -> Result<usize, String> {
    let mut n = 0;
    let mut entries: Vec<_> = fs::read_dir(dir).map_err(|e| e.to_string())?.collect::<Result<_, _>>().map_err(|e| e.to_string())?;
    entries.sort_by_key(|e| e.path());
    for e in entries {
        let v: Value = serde_json::from_slice(&fs::read(e.path()).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        let code = unhex(v["code"].as_str().ok_or("code")?)?;
        if hex(&keccak(&code)) != v["codeHash"].as_str().unwrap_or("") {
            return Err(format!("{}: code does not hash to codeHash", e.path().display()));
        }
        n += 1;
    }
    Ok(n)
}

/// Read the accounts (`0x<address>`) and slots (`0x<address> 0x<slot>`) of `evm-block-replay
/// --missing`, one per line.
pub fn read_extra(path: &Path) -> Result<Vec<([u8; 20], Option<H256>)>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let mut w = l.split_whitespace();
            let a = addr(w.next().unwrap_or(""))?;
            let s = w.next().map(h256).transpose()?;
            Ok((a, s))
        })
        .collect()
}
