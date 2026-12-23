//! `block SLOT`: one finalized block as `getBlock` gives it, every transaction decoded, and the
//! accounts the block wrote with what the metadata says about them before and after.
//!
//! `getBlock` (Solana JSON-RPC, <https://solana.com/docs/rpc/http/getblock>) is called with
//! `encoding: base64` (the exact transaction bytes), `transactionDetails: full`, `rewards: true`
//! and `maxSupportedTransactionVersion: 1`, at `finalized` commitment. The order of
//! `transactions` is the order in which the block's entries hold them (Agave's blockstore
//! flattens the slot's entries), so a transaction's position is its index in the block.
//!
//! Per account, transaction pre and post balances chain: the post balance of one transaction
//! that loads an account is the pre balance of the next that loads it (account locks make the
//! block's execution serial per account). The tool checks this and records any break. So the
//! lamports of every loaded account before the block's first use and after its last are
//! observed, and the token amount for every SPL Token or Token-2022 account the metadata lists.
//! Account data and owners before or after are not in a block; `getHistoricalAccountInfo`
//! (Helius) gives them per transaction, which `transfer` uses.

use crate::rpc::{Outcome, Rpc};
use crate::wire::{self, b58, Tx};
use base64::Engine;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub struct Block {
    pub slot: u64,
    pub value: Value,
    pub raw: PathBuf,
}

/// Codes `getBlock` answers for a slot with no block (Agave `rpc_custom_error.rs`):
/// -32007 skipped, -32009 missing in long-term storage.
const SKIPPED: i64 = -32007;

pub fn fetch(rpc: &mut Rpc, slot: u64) -> Result<Option<Block>, String> {
    let params = json!([slot, {
        "encoding": "base64",
        "transactionDetails": "full",
        "rewards": true,
        "maxSupportedTransactionVersion": 1,
        "commitment": "finalized",
    }]);
    match rpc.call("getBlock", params, &slot.to_string(), false)? {
        (Outcome::Ok(Value::Null), _) => Ok(None),
        (Outcome::Ok(value), raw) => Ok(Some(Block { slot, value, raw })),
        (Outcome::Node(e), _) if e.code == SKIPPED => Ok(None),
        (Outcome::Node(e), _) => Err(format!("getBlock {slot}: node error {}: {}", e.code, e.message)),
    }
}

/// The finalized slot now (`getSlot`, commitment finalized), or the one recorded under `label`.
pub fn finalized_slot(rpc: &mut Rpc, label: &str) -> Result<u64, String> {
    let (v, _) = rpc.result("getSlot", json!([{"commitment": "finalized"}]), label, true)?;
    v.as_u64().ok_or_else(|| "getSlot: not an integer".into())
}

/// The first produced slot at or after `from` within 32 slots (`getBlocks`).
pub fn produced_from(rpc: &mut Rpc, from: u64) -> Result<Vec<u64>, String> {
    let (v, _) = rpc.result("getBlocks", json!([from, from + 63, {"commitment": "finalized"}]), &format!("{from}-{}", from + 63), false)?;
    let slots = v.as_array().ok_or("getBlocks: not an array")?;
    Ok(slots.iter().filter_map(Value::as_u64).collect())
}

/// One transaction of a block: its index, raw bytes and metadata.
pub struct Item<'b> {
    pub index: usize,
    pub raw: Vec<u8>,
    pub meta: &'b Value,
}

pub fn transactions(block: &Value) -> Result<Vec<Item<'_>>, String> {
    let txs = block["transactions"].as_array().ok_or("getBlock: no transactions array")?;
    let b64 = base64::engine::general_purpose::STANDARD;
    txs.iter()
        .enumerate()
        .map(|(index, t)| {
            let enc = t["transaction"][0].as_str().ok_or_else(|| format!("transaction {index}: not base64 encoded"))?;
            let raw = b64.decode(enc).map_err(|e| format!("transaction {index}: base64: {e}"))?;
            Ok(Item { index, raw, meta: &t["meta"] })
        })
        .collect()
}

/// The bank's signature count: the signatures of every transaction the block holds (failed ones
/// paid their fees and count too).
pub fn signature_count(b: &Block) -> Result<u64, String> {
    let mut n = 0u64;
    for it in transactions(&b.value)? {
        n += wire::parse_tx(&it.raw).map_err(|e| format!("slot {} transaction {}: {e}", b.slot, it.index))?.signatures.len() as u64;
    }
    Ok(n)
}

pub fn strings(v: &Value) -> Vec<String> {
    v.as_array().map_or_else(Vec::new, |a| a.iter().filter_map(|s| s.as_str().map(str::to_owned)).collect())
}

pub fn accounts_of(tx: &Tx, meta: &Value) -> Vec<wire::AccountUse> {
    let loaded = &meta["loadedAddresses"];
    wire::account_uses(tx, &strings(&loaded["writable"]), &strings(&loaded["readonly"]))
}

/// Token balances of a transaction keyed by account index: (mint, owner, amount).
pub fn token_balances(list: &Value) -> BTreeMap<usize, (String, String, u64)> {
    let mut out = BTreeMap::new();
    for b in list.as_array().into_iter().flatten() {
        let (Some(i), Some(amount)) = (b["accountIndex"].as_u64(), b["uiTokenAmount"]["amount"].as_str().and_then(|s| s.parse().ok())) else {
            continue;
        };
        let s = |k: &str| b[k].as_str().unwrap_or("").to_owned();
        out.insert(i as usize, (s("mint"), s("owner"), amount));
    }
    out
}

fn u64s(v: &Value) -> Vec<u64> {
    v.as_array().map_or_else(Vec::new, |a| a.iter().filter_map(Value::as_u64).collect())
}

#[derive(Default)]
struct Track {
    first_tx: usize,
    last_tx: usize,
    uses: usize,
    writes: usize,
    lamports_before: u64,
    lamports_after: u64,
    token: Option<(String, String)>,
    token_before: Option<u64>,
    token_after: Option<u64>,
    breaks: Vec<String>,
}

pub struct Derived {
    pub block: Value,
    pub written: Value,
    pub rows: Vec<Value>,
    pub signature_count: u64,
    pub transactions: usize,
    pub vote_transactions: usize,
}

pub fn derive(b: &Block) -> Result<Derived, String> {
    let v = &b.value;
    let items = transactions(v)?;
    let mut signature_count = 0u64;
    let mut vote_transactions = 0usize;
    let mut out_txs = Vec::with_capacity(items.len());
    let mut track: BTreeMap<String, Track> = BTreeMap::new();
    let b64 = base64::engine::general_purpose::STANDARD;
    for it in &items {
        let tx = wire::parse_tx(&it.raw).map_err(|e| format!("slot {} transaction {}: {e}", b.slot, it.index))?;
        signature_count += tx.signatures.len() as u64;
        let uses = accounts_of(&tx, it.meta);
        let pre = u64s(&it.meta["preBalances"]);
        let post = u64s(&it.meta["postBalances"]);
        if pre.len() != uses.len() || post.len() != uses.len() {
            return Err(format!("slot {} transaction {}: {} accounts but {} / {} balances", b.slot, it.index, uses.len(), pre.len(), post.len()));
        }
        let pre_tok = token_balances(&it.meta["preTokenBalances"]);
        let post_tok = token_balances(&it.meta["postTokenBalances"]);
        let programs: Vec<&str> = tx.instructions.iter().map(|ix| uses.get(usize::from(ix.program)).map_or("?", |u| u.address.as_str())).collect();
        if programs.iter().any(|p| *p == wire::VOTE_PROGRAM) {
            vote_transactions += 1;
        }
        for (i, u) in uses.iter().enumerate() {
            let t = track.entry(u.address.clone()).or_default();
            if t.uses == 0 {
                t.first_tx = it.index;
                t.lamports_before = pre[i];
            } else if t.lamports_after != pre[i] {
                t.breaks.push(format!("lamports {} after transaction {}, {} before {}", t.lamports_after, t.last_tx, pre[i], it.index));
            }
            let before = t.last_tx;
            t.uses += 1;
            t.writes += usize::from(u.writable);
            t.last_tx = it.index;
            t.lamports_after = post[i];
            if let Some((mint, owner, amount)) = pre_tok.get(&i) {
                match t.token_after {
                    None if t.token_before.is_none() => t.token_before = Some(*amount),
                    Some(prev) if prev != *amount => t.breaks.push(format!("token amount {prev} after transaction {before}, {amount} before {}", it.index)),
                    _ => {}
                }
                t.token.get_or_insert_with(|| (mint.clone(), owner.clone()));
            }
            if let Some((mint, owner, amount)) = post_tok.get(&i) {
                t.token_after = Some(*amount);
                t.token.get_or_insert_with(|| (mint.clone(), owner.clone()));
            }
        }
        out_txs.push(json!({
            "index": it.index,
            "version": tx.version.name(),
            "raw_base64": b64.encode(&it.raw),
            "signatures": tx.signatures.iter().map(|s| b58(&s[..])).collect::<Vec<_>>(),
            "message_range": [tx.message.start, tx.message.end],
            "recent_blockhash": b58(tx.blockhash),
            "accounts": uses.iter().enumerate().map(|(i, u)| json!({
                "address": u.address, "signer": u.signer, "requested_writable": u.requested_writable,
                "writable": u.writable, "source": u.source, "lamports_pre": pre[i], "lamports_post": post[i],
                "token_pre": pre_tok.get(&i).map(|t| t.2), "token_post": post_tok.get(&i).map(|t| t.2),
            })).collect::<Vec<_>>(),
            "lookup_tables": tx.lookups.iter().map(|l| json!({"table": b58(l.table), "writable": l.writable, "readonly": l.readonly})).collect::<Vec<_>>(),
            "programs": programs,
            "fee": it.meta["fee"],
            "err": it.meta["err"],
            "compute_units": it.meta["computeUnitsConsumed"],
        }));
    }
    let mut rows = Vec::new();
    let mut breaks = Map::new();
    let (mut changed, mut with_token) = (0usize, 0usize);
    for (address, t) in &track {
        if t.writes == 0 {
            continue;
        }
        if !t.breaks.is_empty() {
            breaks.insert(address.clone(), json!(t.breaks));
        }
        changed += usize::from(t.lamports_before != t.lamports_after);
        with_token += usize::from(t.token.is_some());
        let (mint, owner) = t.token.as_ref().map_or((None, None), |(m, o)| (Some(m), Some(o)));
        rows.push(json!([
            address, t.first_tx, t.last_tx, t.uses, t.writes, t.lamports_before, t.lamports_after,
            mint, owner, t.token_before, t.token_after,
        ]));
    }
    let header = json!({
        "slot": b.slot,
        "parent_slot": v["parentSlot"],
        "blockhash": v["blockhash"],
        "previous_blockhash": v["previousBlockhash"],
        "block_height": v["blockHeight"],
        "block_time": v["blockTime"],
        "signature_count": signature_count,
        "transaction_count": items.len(),
        "vote_transaction_count": vote_transactions,
        "raw_response": b.raw.file_name().and_then(|n| n.to_str()),
    });
    let mut block = header.clone();
    block["rewards"] = v["rewards"].clone();
    block["transactions"] = Value::Array(out_txs);
    let mut w = header;
    w["written_accounts"] = json!(rows.len());
    w["written_accounts_lamports_changed"] = json!(changed);
    w["written_token_accounts"] = json!(with_token);
    w["balance_chain_breaks"] = Value::Object(breaks);
    w["rewards"] = v["rewards"].clone();
    w["columns"] = json!([
        "address", "first_transaction", "last_transaction", "loads", "writable_loads",
        "lamports_before", "lamports_after", "token_mint", "token_owner", "token_before", "token_after",
    ]);
    Ok(Derived { block, written: w, rows, signature_count, transactions: items.len(), vote_transactions })
}

pub fn write_json(path: &Path, v: &Value) -> Result<(), String> {
    let mut s = serde_json::to_string_pretty(v).map_err(|e| e.to_string())?;
    s.push('\n');
    std::fs::write(path, s).map_err(|e| format!("writing {}: {e}", path.display()))
}

/// `head` pretty-printed with one more key, `key`, holding `rows` one compact row per line:
/// long tables stay readable line by line and a fraction of their pretty-printed size.
pub fn write_rows(path: &Path, head: &Value, key: &str, rows: &[Value]) -> Result<(), String> {
    if head.get(key).is_some() {
        return Err(format!("write_rows: {key} is already a key of the head"));
    }
    let mut s = serde_json::to_string_pretty(head).map_err(|e| e.to_string())?;
    if !s.ends_with('}') || s.len() < 2 {
        return Err("write_rows: head is not an object".into());
    }
    s.pop();
    if s.trim_end().ends_with('{') {
        s.truncate(s.trim_end().len());
        s.push('\n');
    } else {
        s.truncate(s.trim_end().len());
        s.push_str(",\n");
    }
    s.push_str(&format!("  {}: [\n", Value::from(key)));
    for (i, r) in rows.iter().enumerate() {
        s.push_str("    ");
        s.push_str(&r.to_string());
        s.push_str(if i + 1 < rows.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ]\n}\n");
    debug_assert!(serde_json::from_str::<Value>(&s).is_ok());
    std::fs::write(path, s).map_err(|e| format!("writing {}: {e}", path.display()))
}

pub fn run(rpc: &mut Rpc, out: &Path, which: &str) -> Result<(), String> {
    let slot = match which {
        "finalized" => finalized_slot(rpc, "finalized")?,
        s => s.parse().map_err(|_| format!("block: {s} is neither a slot nor `finalized`"))?,
    };
    // A finalized slot may have been skipped; take the first produced slot from there.
    let slot = match fetch(rpc, slot)? {
        Some(b) => b,
        None => {
            let next = produced_from(rpc, slot)?.into_iter().find(|&s| s >= slot).ok_or("no produced slot within 64")?;
            eprintln!("slot {slot} has no block; using {next}");
            fetch(rpc, next)?.ok_or_else(|| format!("getBlock {next}: listed by getBlocks but absent"))?
        }
    };
    let d = derive(&slot)?;
    let bp = out.join(format!("block-{}.json", slot.slot));
    let wp = out.join(format!("block-{}-written.json", slot.slot));
    write_json(&bp, &d.block)?;
    write_rows(&wp, &d.written, "accounts", &d.rows)?;
    println!("block {}: parent {}, blockhash {}, {} transactions ({} vote), signature count {}",
        slot.slot, slot.value["parentSlot"], slot.value["blockhash"].as_str().unwrap_or("?"), d.transactions, d.vote_transactions, d.signature_count);
    println!("  written accounts {} (lamports changed {}, token accounts {}), balance chain breaks {}",
        d.rows.len(), d.written["written_accounts_lamports_changed"], d.written["written_token_accounts"], d.written["balance_chain_breaks"].as_object().map_or(0, serde_json::Map::len));
    println!("  wrote {} and {}", bp.display(), wp.display());
    Ok(())
}
