//! The recording of one block on disk, and its offline verification.
//!
//! `mainnet/<N>/` holds:
//! - `block.json`: the headers of blocks N-256..=N as RLP (hex, oldest first), the signed
//!   transactions of N in order, its withdrawals, its receipts (type, status, cumulative gas,
//!   logs), and the touched set (every account and storage slot the block's execution reads or
//!   writes, sorted).
//! - `pre.nodes`: the trie nodes that prove the touched set at N-1 (account trie and storage
//!   tries), plus the nodes a deletion merges into its parent, each as its RLP encoding,
//!   concatenated in order of their Keccak. Every node is reachable from header N-1's state root.
//! - `post.nodes`: the nodes that prove the touched set at N and that `pre.nodes` lacks, in the
//!   same form. With `pre.nodes` they resolve the touched set from header N's state root.
//! - `codes.bin`: the code of every touched account that has code at N-1, each as an RLP byte
//!   string, concatenated in order of its Keccak.

use crate::block::{child_excess_blob_gas, fork_at, Header, Receipt, Withdrawal};
use crate::rlp;
use crate::trie::{empty_root, h256, hex, keccak, unhex, Nodes, H256};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const FORMAT: &str = "ethcap-1";
pub const HISTORY: u64 = 256;

/// An account as the state trie stores it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    pub nonce: u64,
    pub balance: Vec<u8>,
    pub storage_root: H256,
    pub code_hash: H256,
}

impl Account {
    pub fn decode(enc: &[u8]) -> Result<Account, String> {
        let it = rlp::decode(enc)?;
        let l = it.list()?;
        if l.len() != 4 {
            return Err("account is not a four-item list".into());
        }
        Ok(Account {
            nonce: l[0].u64()?,
            balance: l[1].uint()?,
            storage_root: l[2].bytes()?.try_into().map_err(|_| "storage root not 32 bytes")?,
            code_hash: l[3].bytes()?.try_into().map_err(|_| "code hash not 32 bytes")?,
        })
    }
}

/// A slot value as a storage trie stores it: the RLP of the trimmed big-endian word.
pub fn decode_slot(enc: &[u8]) -> Result<Vec<u8>, String> {
    rlp::decode(enc)?.uint()
}

pub fn empty_code_hash() -> H256 {
    keccak(&[])
}

pub struct Touched {
    pub address: [u8; 20],
    pub slots: BTreeSet<H256>,
}

pub fn write_nodes(path: &Path, nodes: &Nodes) -> Result<usize, String> {
    let mut out = Vec::new();
    for enc in nodes.map.values() {
        out.extend_from_slice(enc);
    }
    fs::write(path, &out).map_err(|e| format!("writing {}: {e}", path.display()))?;
    Ok(out.len())
}

/// Read a node file: concatenated encodings in strictly increasing order of Keccak.
pub fn read_nodes(path: &Path) -> Result<Nodes, String> {
    let b = fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let mut nodes = Nodes::default();
    let mut i = 0;
    let mut last: Option<H256> = None;
    while i < b.len() {
        let (_, n) = rlp::decode_prefix(&b[i..])?;
        let h = nodes.insert(b[i..i + n].to_vec());
        if last.is_some_and(|l| l >= h) {
            return Err(format!("{}: nodes not in increasing order of Keccak", path.display()));
        }
        last = Some(h);
        i += n;
    }
    Ok(nodes)
}

pub fn write_codes(path: &Path, codes: &BTreeMap<H256, Vec<u8>>) -> Result<usize, String> {
    let mut out = Vec::new();
    for c in codes.values() {
        rlp::encode_bytes(&mut out, c);
    }
    fs::write(path, &out).map_err(|e| format!("writing {}: {e}", path.display()))?;
    Ok(out.len())
}

pub fn read_codes(path: &Path) -> Result<BTreeMap<H256, Vec<u8>>, String> {
    let b = fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let mut out = BTreeMap::new();
    let mut i = 0;
    let mut last: Option<H256> = None;
    while i < b.len() {
        let (it, n) = rlp::decode_prefix(&b[i..])?;
        let code = it.bytes()?.to_vec();
        let h = keccak(&code);
        if last.is_some_and(|l| l >= h) {
            return Err("codes not in increasing order of Keccak".into());
        }
        last = Some(h);
        out.insert(h, code);
        i += n;
    }
    Ok(out)
}

pub fn parse_touched(v: &Value) -> Result<Vec<Touched>, String> {
    v.as_array()
        .ok_or("touched is not an array")?
        .iter()
        .map(|t| {
            let a = unhex(t.get("address").and_then(Value::as_str).ok_or("touched entry lacks address")?)?;
            let address: [u8; 20] = a.as_slice().try_into().map_err(|_| "address not 20 bytes")?;
            let slots = t
                .get("slots")
                .and_then(Value::as_array)
                .ok_or("touched entry lacks slots")?
                .iter()
                .map(|s| h256(s.as_str().unwrap_or("")))
                .collect::<Result<_, _>>()?;
            Ok(Touched { address, slots })
        })
        .collect()
}

/// The values of the touched set in the trie with root `root`, as the `post` entries of the
/// recording write them. A node the set lacks is an error.
pub fn state_of(nodes: &Nodes, root: &H256, touched: &[Touched], roots: &mut Vec<H256>) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    for t in touched {
        let acc = nodes
            .get(root, &keccak(&t.address), &mut Vec::new())
            .map_err(|e| format!("account {}: {e}", hex(&t.address)))?
            .map(|enc| Account::decode(&enc))
            .transpose()?;
        let mut slots = Vec::new();
        let sroot = acc.as_ref().map_or(empty_root(), |a| a.storage_root);
        roots.push(sroot);
        for s in &t.slots {
            let v = nodes
                .get(&sroot, &keccak(s), &mut Vec::new())
                .map_err(|e| format!("slot {} of {}: {e}", hex(s), hex(&t.address)))?
                .map(|enc| decode_slot(&enc))
                .transpose()?;
            if let Some(v) = v {
                slots.push(json!([hex(s), hex(&v)]));
            }
        }
        out.push(match acc {
            None => json!({"address": hex(&t.address), "absent": true}),
            Some(a) => json!({
                "address": hex(&t.address),
                "nonce": a.nonce,
                "balance": hex(&a.balance),
                "storageRoot": hex(&a.storage_root),
                "codeHash": hex(&a.code_hash),
                "slots": slots,
            }),
        });
    }
    Ok(out)
}

/// Check that every node of the set is reachable from `roots`.
fn all_reachable(nodes: &Nodes, roots: &[H256], what: &str) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for r in roots {
        nodes.reachable(r, &mut seen)?;
    }
    let stray = nodes.map.keys().filter(|h| !seen.contains(*h)).count();
    if stray > 0 {
        return Err(format!("{what}: {stray} nodes are not reachable from the state root and the touched storage roots"));
    }
    Ok(())
}

pub struct Summary {
    pub lines: Vec<String>,
}

/// Re-verify a recording without the network.
pub fn verify(dir: &Path) -> Result<Summary, String> {
    let mut lines = Vec::new();
    let bj: Value = serde_json::from_slice(&fs::read(dir.join("block.json")).map_err(|e| format!("block.json: {e}"))?)
        .map_err(|e| format!("block.json: {e}"))?;
    let s = |k: &str| bj.get(k).and_then(Value::as_str).ok_or_else(|| format!("block.json lacks {k}"));
    if s("format")? != FORMAT {
        return Err("unknown format".into());
    }
    // Headers: each hashes to its child's parent hash; the last is block N.
    let hs = bj.get("headers").and_then(Value::as_array).ok_or("no headers")?;
    let headers: Vec<Header> =
        hs.iter().map(|h| Header::decode(&unhex(h.as_str().unwrap_or(""))?)).collect::<Result<_, _>>()?;
    for w in headers.windows(2) {
        if w[1].h256("parentHash")? != w[0].hash {
            return Err("header chain broken".into());
        }
        if w[1].u64("number")? != w[0].u64("number")? + 1 {
            return Err("header numbers not consecutive".into());
        }
    }
    let [.., parent, n] = headers.as_slice() else {
        return Err("block N and its parent need two headers".into());
    };
    let number = bj.get("number").and_then(Value::as_u64).ok_or("no number")?;
    if n.u64("number")? != number || hex(&n.hash) != s("hash")? {
        return Err("block N's header does not hash to the recorded hash".into());
    }
    lines.push(format!("headers {}..={} chain to {}", headers[0].u64("number")?, number, hex(&n.hash)));
    let fork = fork_at(n.u64("timestamp")?)?;
    if fork != s("fork")? {
        return Err(format!("recorded fork {} but the timestamp says {fork}", s("fork")?));
    }
    if n.len() != 21 {
        return Err(format!("header N has {} fields; Prague through the BPO forks have 21", n.len()));
    }
    let excess = child_excess_blob_gas(parent, n.u64("timestamp")?)?;
    if excess != n.u64("excessBlobGas")? {
        return Err(format!("excess blob gas {} but the {fork} schedule gives {excess}", n.u64("excessBlobGas")?));
    }
    lines.push(format!("fork {fork}: header shape and the excess blob gas agree with its schedule"));
    // Body roots.
    let txs: Vec<Vec<u8>> = bj
        .get("transactions")
        .and_then(Value::as_array)
        .ok_or("no transactions")?
        .iter()
        .map(|t| unhex(t.as_str().unwrap_or("")))
        .collect::<Result<_, _>>()?;
    if crate::trie::ordered_root(&txs) != n.h256("transactionsRoot")? {
        return Err("transactions root differs".into());
    }
    let receipts: Vec<Receipt> = bj
        .get("receipts")
        .and_then(Value::as_array)
        .ok_or("no receipts")?
        .iter()
        .map(Receipt::from_json)
        .collect::<Result<_, _>>()?;
    if receipts.len() != txs.len() {
        return Err("receipt count differs from transaction count".into());
    }
    let enc: Vec<Vec<u8>> = receipts.iter().map(Receipt::encode).collect();
    if crate::trie::ordered_root(&enc) != n.h256("receiptsRoot")? {
        return Err("receipts root differs".into());
    }
    let mut bloom = [0u8; 256];
    for r in &receipts {
        for (b, x) in bloom.iter_mut().zip(r.bloom()) {
            *b |= x;
        }
    }
    if bloom.as_slice() != n.field("logsBloom")? {
        return Err("logs bloom differs".into());
    }
    if receipts.last().map_or(0, |r| r.cumulative_gas) != n.u64("gasUsed")? {
        return Err("gas used differs from the last cumulative gas".into());
    }
    let ws: Vec<Withdrawal> = bj
        .get("withdrawals")
        .and_then(Value::as_array)
        .ok_or("no withdrawals")?
        .iter()
        .map(Withdrawal::from_json)
        .collect::<Result<_, _>>()?;
    let wenc: Vec<Vec<u8>> = ws.iter().map(Withdrawal::encode).collect();
    if crate::trie::ordered_root(&wenc) != n.h256("withdrawalsRoot")? {
        return Err("withdrawals root differs".into());
    }
    let logs: usize = receipts.iter().map(|r| r.logs.len()).sum();
    lines.push(format!(
        "{} transactions, {} receipts ({} logs, bloom and gas used agree), {} withdrawals: roots agree with header N",
        txs.len(),
        receipts.len(),
        logs,
        ws.len()
    ));
    // State.
    let touched = parse_touched(bj.get("touched").ok_or("no touched")?)?;
    let slots: usize = touched.iter().map(|t| t.slots.len()).sum();
    let pre = read_nodes(&dir.join("pre.nodes"))?;
    let pre_root = parent.h256("stateRoot")?;
    let mut roots = vec![pre_root];
    let pre_state = state_of(&pre, &pre_root, &touched, &mut roots)?;
    all_reachable(&pre, &roots, "pre.nodes")?;
    lines.push(format!(
        "pre.nodes: {} nodes; {} accounts and {} slots resolve from header N-1's state root; every node reachable",
        pre.map.len(),
        touched.len(),
        slots
    ));
    let codes = read_codes(&dir.join("codes.bin"))?;
    let mut used = BTreeSet::new();
    for a in &pre_state {
        if let Some(ch) = a.get("codeHash").and_then(Value::as_str) {
            let ch = h256(ch)?;
            if ch != empty_code_hash() {
                if !codes.contains_key(&ch) {
                    return Err(format!("code {} of {} is not recorded", hex(&ch), a["address"]));
                }
                used.insert(ch);
            }
        }
    }
    if used.len() != codes.len() {
        return Err("codes.bin holds code no touched account has".into());
    }
    lines.push(format!("codes.bin: {} codes, each the code of a touched account at N-1", codes.len()));
    let post = read_nodes(&dir.join("post.nodes"))?;
    if let Some(h) = post.map.keys().find(|h| pre.map.contains_key(*h)) {
        return Err(format!("post.nodes repeats {} of pre.nodes", hex(h)));
    }
    let mut both = Nodes::default();
    both.map = pre.map.iter().chain(post.map.iter()).map(|(h, e)| (*h, e.clone())).collect();
    let post_root = n.h256("stateRoot")?;
    let mut proots = vec![post_root];
    let post_state = state_of(&both, &post_root, &touched, &mut proots)?;
    let mut seen = BTreeSet::new();
    for r in &proots {
        both.reachable(r, &mut seen)?;
    }
    let stray = post.map.keys().filter(|h| !seen.contains(*h)).count();
    if stray > 0 {
        return Err(format!("post.nodes: {stray} nodes are not reachable from header N's state root"));
    }
    let changed = pre_state.iter().zip(&post_state).filter(|(a, b)| a != b).count();
    lines.push(format!(
        "post.nodes: {} nodes beside pre.nodes; with them the touched set resolves from header N's state root ({changed} accounts differ from N-1); every node reachable",
        post.map.len()
    ));
    Ok(Summary { lines })
}

/// The receipts, withdrawals and headers as the recording writes them.
pub fn block_json(
    number: u64,
    hash: &H256,
    fork: &str,
    provenance: &str,
    headers: &[Vec<u8>],
    txs: &[Vec<u8>],
    withdrawals: &[Withdrawal],
    receipts: &[Receipt],
    touched: &[Touched],
) -> Value {
    json!({
        "format": FORMAT,
        "chainId": 1,
        "number": number,
        "hash": hex(hash),
        "fork": fork,
        "provenance": provenance,
        "headers": headers.iter().map(|h| hex(h)).collect::<Vec<_>>(),
        "transactions": txs.iter().map(|t| hex(t)).collect::<Vec<_>>(),
        "withdrawals": withdrawals.iter().map(Withdrawal::to_json).collect::<Vec<_>>(),
        "receipts": receipts.iter().map(Receipt::to_json).collect::<Vec<_>>(),
        "touched": touched.iter().map(|t| json!({
            "address": hex(&t.address),
            "slots": t.slots.iter().map(|s| hex(s)).collect::<Vec<_>>(),
        })).collect::<Vec<_>>(),
    })
}

