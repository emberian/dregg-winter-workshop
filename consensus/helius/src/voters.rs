//! `voters`: the Alpenglow voter table of the current epoch, in Agave's rank order.
//!
//! A certificate's signer bitmap indexes validators by rank in this table, and its stake decides
//! whether a certificate reaches a threshold; it is what a receiver holds as its checkpoint's
//! schedule. Agave 4.5 serves it as `getVatActiveSetRankMap`; Helius answers that method with
//! -32601 (method not found), so the table is rebuilt here from what Helius does serve:
//!
//! * `getVoteAccounts` (finalized): every vote account with its `activatedStake` in the current
//!   epoch and its node identity;
//! * `getMultipleAccounts` over those vote accounts, the first 193 bytes of each
//!   (`dataSlice`): a vote state V4 (`solana-vote-interface` 7.4, `VoteStateV4`, bincode: u32
//!   variant 3, node, withdrawer, two collectors, two u16 commissions, u64 pending rewards, then
//!   `Option<[u8; 48]>` BLS key with its tag byte at offset 144) holds the compressed BLS key.
//!
//! The table then follows `BLSPubkeyToRankMap::new` (Agave `solana-runtime` 4.5,
//! `epoch_stakes.rs`): accounts with nonzero stake and a BLS key, dropping any whose BLS key or
//! node appears on two accounts, ordered by stake descending and then compressed key ascending;
//! the total stake is the sum over the table. Two things differ from Agave's own input: Agave
//! reads node and key from the epoch's stake snapshot, here they are the vote accounts' current
//! state, and Agave also drops a key that does not decompress to a curve point, which this tool
//! does not check.

use crate::block::write_rows;
use crate::rpc::Rpc;
use crate::wire::{b58, hex};
use base64::Engine;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

const BLS_TAG: usize = 144;
const SLICE: usize = BLS_TAG + 1 + 48;

struct Entry {
    vote: String,
    node: String,
    stake: u64,
    bls: [u8; 48],
}

pub fn run(rpc: &mut Rpc, out: &Path) -> Result<(), String> {
    let (epoch, _) = rpc.result("getEpochInfo", json!([{"commitment": "finalized"}]), "now", true)?;
    let (va, va_raw) = rpc.result("getVoteAccounts", json!([{"commitment": "finalized"}]), "now", true)?;
    let mut accounts: Vec<(String, String, u64)> = Vec::new();
    for side in ["current", "delinquent"] {
        for a in va[side].as_array().into_iter().flatten() {
            let (Some(v), Some(n), Some(s)) = (a["votePubkey"].as_str(), a["nodePubkey"].as_str(), a["activatedStake"].as_u64()) else {
                return Err(format!("getVoteAccounts: malformed entry in {side}"));
            };
            accounts.push((v.to_owned(), n.to_owned(), s));
        }
    }
    accounts.sort();
    let b64 = base64::engine::general_purpose::STANDARD;
    let mut entries = Vec::new();
    let mut versions: BTreeMap<String, usize> = BTreeMap::new();
    let mut node_mismatch = Vec::new();
    let mut raws = Vec::new();
    let tag = epoch["epoch"].as_u64().map_or_else(|| "now".to_owned(), |e| format!("epoch{e}"));
    for (c, chunk) in accounts.chunks(100).enumerate() {
        let keys: Vec<&str> = chunk.iter().map(|a| a.0.as_str()).collect();
        let (v, raw) = rpc.result("getMultipleAccounts", json!([keys, {"encoding": "base64", "commitment": "finalized", "dataSlice": {"offset": 0, "length": SLICE}}]), &format!("voters-{tag}-{c}"), true)?;
        raws.push(raw.file_name().and_then(|n| n.to_str()).unwrap_or("").to_owned());
        for (a, acc) in chunk.iter().zip(v["value"].as_array().ok_or("getMultipleAccounts: no value array")?) {
            let data = acc["data"][0].as_str().map(|s| b64.decode(s)).transpose().map_err(|e| format!("{}: {e}", a.0))?.unwrap_or_default();
            let variant = (data.len() >= 4).then(|| u32::from_le_bytes(data[0..4].try_into().unwrap()));
            *versions.entry(variant.map_or("none".into(), |v| v.to_string())).or_default() += 1;
            if variant != Some(3) || data.len() < SLICE || data[BLS_TAG] != 1 || a.2 == 0 {
                continue;
            }
            if b58(&data[4..36]) != a.1 {
                node_mismatch.push(a.0.clone());
            }
            entries.push(Entry { vote: a.0.clone(), node: a.1.clone(), stake: a.2, bls: data[BLS_TAG + 1..SLICE].try_into().unwrap() });
        }
    }
    let mut bls_count: BTreeMap<[u8; 48], usize> = BTreeMap::new();
    let mut node_count: BTreeMap<&str, usize> = BTreeMap::new();
    for e in &entries {
        *bls_count.entry(e.bls).or_default() += 1;
        *node_count.entry(e.node.as_str()).or_default() += 1;
    }
    let (mut table, dropped): (Vec<&Entry>, Vec<&Entry>) = entries.iter().partition(|e| bls_count[&e.bls] == 1 && node_count[e.node.as_str()] == 1);
    table.sort_by(|a, b| b.stake.cmp(&a.stake).then(a.bls.cmp(&b.bls)));
    let total: u64 = table.iter().map(|e| e.stake).sum();
    let all: u64 = accounts.iter().map(|a| a.2).sum();
    let doc = json!({
        "epoch": epoch["epoch"],
        "read_at_slot": epoch["absoluteSlot"],
        "total_stake": total,
        "stake_of_all_vote_accounts": all,
        "vote_accounts": accounts.len(),
        "vote_state_variants": versions,
        "dropped_for_shared_key_or_node": dropped.iter().map(|e| &e.vote).collect::<Vec<_>>(),
        "node_differs_from_vote_state": node_mismatch,
        "raw_responses": {"getVoteAccounts": va_raw.file_name().and_then(|n| n.to_str()), "getMultipleAccounts": raws},
        "columns": ["rank", "vote_account", "node", "bls_pubkey_compressed_hex", "stake"],
    });
    let rows: Vec<Value> = table.iter().enumerate().map(|(rank, e)| json!([rank, e.vote, e.node, hex(&e.bls), e.stake])).collect();
    let p = out.join(format!("voters-{tag}.json"));
    write_rows(&p, &doc, "table", &rows)?;
    println!("voters of epoch {}: {} ranked of {} vote accounts, table stake {} of {} ({:.4})",
        epoch["epoch"], rows.len(), accounts.len(), total, all, total as f64 / all.max(1) as f64);
    println!("  vote state variants {:?}; dropped {}; node differs from vote state {}", versions, dropped.len(), doc["node_differs_from_vote_state"].as_array().map_or(0, Vec::len));
    println!("  wrote {}", p.display());
    Ok(())
}
