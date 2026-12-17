//! `transfer [SLOT]`: one SPL Token `Transfer` from a finalized block, with the full state of the
//! accounts it wrote immediately before and after it.
//!
//! The transaction is the first in the block (or in the next produced blocks, at most eight)
//! that succeeded and holds exactly one instruction: the SPL Token program's `Transfer`
//! (tag 3, nine data bytes) with three accounts, the third a signer, so the owner signs alone.
//!
//! Account state comes from two independent routes, both recorded:
//! * **observed**: Helius `getHistoricalAccountInfo` (<https://www.helius.dev/docs/rpc/historical-accounts>)
//!   at `{slot, transactionIndex: i}` is the state right after transaction `i`, and at
//!   `{slot, transactionIndex: i-1}` (or `{slot: slot-1}` for the first transaction) the state
//!   right before it. Coverage starts at slot 444,959,999. Each image is checked against the
//!   block's own metadata: lamports against `preBalances`/`postBalances` and the token amount
//!   against `preTokenBalances`/`postTokenBalances`.
//! * **current, then reconstructed**: `getMultipleAccounts` (base64, `minContextSlot`) reads the
//!   accounts now, and `getSignaturesForAddress` lists the transactions that touched each one
//!   since; when none followed the transfer, the current image is its post-state, and its
//!   pre-state is that image with lamports (bytes 0..8) set to the pre balance and, for a token
//!   account, the amount (data bytes 64..72) set to the pre token amount. The reconstruction is
//!   compared byte for byte with the observed pre-state.

use crate::block::{self, write_json, Block};
use crate::rpc::{Outcome, Rpc};
use crate::wire::{self, b58, hex, key32};
use base64::Engine;
use serde_json::{json, Value};
use std::path::Path;

struct Found {
    index: usize,
    raw: Vec<u8>,
}

fn find(b: &Block) -> Result<Option<Found>, String> {
    let mut fallback = None;
    for it in block::transactions(&b.value)? {
        if !it.meta["err"].is_null() {
            continue;
        }
        let tx = wire::parse_tx(&it.raw).map_err(|e| format!("slot {} transaction {}: {e}", b.slot, it.index))?;
        let [ix] = tx.instructions.as_slice() else { continue };
        let uses = block::accounts_of(&tx, it.meta);
        let program = uses.get(usize::from(ix.program)).map(|u| u.address.as_str());
        if program != Some(wire::TOKEN_PROGRAM) || ix.data.len() != 9 || ix.data[0] != 3 || ix.accounts.len() != 3 {
            continue;
        }
        let a = |k: usize| &uses[usize::from(ix.accounts[k])];
        if !a(2).signer || a(0).address == a(1).address || !a(0).writable || !a(1).writable {
            continue;
        }
        // Prefer the owner paying its own fee: then the transaction writes exactly three accounts.
        if ix.accounts[2] == 0 {
            return Ok(Some(Found { index: it.index, raw: it.raw }));
        }
        fallback.get_or_insert(Found { index: it.index, raw: it.raw });
    }
    Ok(fallback)
}

/// An account image as `getAccountInfo` returns it (base64 data).
struct Image {
    lamports: u64,
    data: Vec<u8>,
    owner: String,
    executable: bool,
}

fn image(v: &Value) -> Result<Option<Image>, String> {
    if v.is_null() {
        return Ok(None);
    }
    let data = v["data"][0].as_str().ok_or("account data is not base64")?;
    Ok(Some(Image {
        lamports: v["lamports"].as_u64().ok_or("account without lamports")?,
        data: base64::engine::general_purpose::STANDARD.decode(data).map_err(|e| format!("account data: {e}"))?,
        owner: v["owner"].as_str().ok_or("account without owner")?.to_owned(),
        executable: v["executable"].as_bool().unwrap_or(false),
    }))
}

impl Image {
    fn lattice(&self, address: &str) -> Result<Vec<u8>, String> {
        Ok(wire::lattice_image(self.lamports, &self.data, self.executable, &key32(&self.owner)?, &key32(address)?))
    }
    fn token_amount(&self) -> Option<u64> {
        wire::token_account(&self.data).ok().map(|t| t.amount)
    }
    fn json(&self, address: &str) -> Result<Value, String> {
        Ok(json!({
            "lamports": self.lamports,
            "owner": self.owner,
            "executable": self.executable,
            "data_len": self.data.len(),
            "data_base64": base64::engine::general_purpose::STANDARD.encode(&self.data),
            "token_amount": self.token_amount(),
            "lattice_image_hex": hex(&self.lattice(address)?),
        }))
    }
}

fn diff(a: &[u8], b: &[u8]) -> Vec<usize> {
    let mut d: Vec<usize> = a.iter().zip(b).enumerate().filter(|(_, (x, y))| x != y).map(|(i, _)| i).collect();
    d.extend(a.len().min(b.len())..a.len().max(b.len()));
    d
}

/// Ranges of consecutive offsets, for reading.
fn ranges(offsets: &[usize]) -> Vec<[usize; 2]> {
    let mut out: Vec<[usize; 2]> = Vec::new();
    for &o in offsets {
        match out.last_mut() {
            Some(r) if r[1] == o => r[1] = o + 1,
            _ => out.push([o, o + 1]),
        }
    }
    out
}

/// `getHistoricalAccountInfo`, or the node's refusal (Helius serves it on Business plans and up:
/// other keys get -32001 "Method not available on your current plan").
fn historical(rpc: &mut Rpc, address: &str, query: Value, label: &str) -> Result<Result<(Option<Image>, Value), String>, String> {
    let (v, raw) = match rpc.call("getHistoricalAccountInfo", json!([address, query, {"encoding": "base64"}]), label, false)? {
        (Outcome::Ok(v), raw) => (v, raw),
        (Outcome::Node(e), _) => return Ok(Err(format!("getHistoricalAccountInfo refused: {} {}", e.code, e.message))),
    };
    let img = image(&v["value"])?;
    Ok(Ok((img, json!({"query": query, "lastUpdatedAt": v["lastUpdatedAt"], "context": v["context"], "raw_response": raw.file_name().and_then(|n| n.to_str())}))))
}

/// Indices of the block's transactions after `index` that load `address` writable.
fn in_block_after(b: &Block, index: usize, address: &str) -> Result<Vec<usize>, String> {
    let mut out = Vec::new();
    for it in block::transactions(&b.value)?.into_iter().skip(index + 1) {
        let tx = wire::parse_tx(&it.raw).map_err(|e| format!("slot {} transaction {}: {e}", b.slot, it.index))?;
        if block::accounts_of(&tx, it.meta).iter().any(|u| u.writable && u.address == address) {
            out.push(it.index);
        }
    }
    Ok(out)
}

/// How many slots back from the finalized tip `transfer` searches.
const SEARCH: u64 = 48;

pub fn run(rpc: &mut Rpc, out: &Path, which: Option<&str>) -> Result<(), String> {
    // A given slot is searched alone; otherwise the newest finalized blocks, newest first, so
    // that the accounts are read as soon after the transfer as the run allows.
    let candidates: Vec<u64> = match which {
        None | Some("finalized") => {
            let tip = block::finalized_slot(rpc, "finalized")?;
            let mut s = block::produced_from(rpc, tip.saturating_sub(SEARCH - 1))?;
            s.retain(|&x| x <= tip);
            s.reverse();
            s
        }
        Some(s) => vec![s.parse().map_err(|_| format!("transfer: {s} is not a slot"))?],
    };
    let mut chosen = None;
    for s in candidates {
        let Some(b) = block::fetch(rpc, s)? else { continue };
        if let Some(f) = find(&b)? {
            chosen = Some((b, f));
            break;
        }
    }
    let (b, f) = chosen.ok_or("no single-instruction SPL Token Transfer in the blocks searched")?;
    let slot = b.slot;
    let tx = wire::parse_tx(&f.raw)?;
    let item = &b.value["transactions"][f.index];
    let meta = &item["meta"];
    let uses = block::accounts_of(&tx, meta);
    let ix = &tx.instructions[0];
    let amount = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
    let pre_bal = &meta["preBalances"];
    let post_bal = &meta["postBalances"];
    let pre_tok = block::token_balances(&meta["preTokenBalances"]);
    let post_tok = block::token_balances(&meta["postTokenBalances"]);
    let role = |i: usize| -> Vec<&str> {
        let mut r = Vec::new();
        if i == 0 {
            r.push("fee payer");
        }
        for (k, name) in ["source", "destination", "owner"].iter().enumerate() {
            if usize::from(ix.accounts[k]) == i {
                r.push(name);
            }
        }
        if usize::from(ix.program) == i {
            r.push("program");
        }
        r
    };

    // Route 2 first, so that "current" is read as close to the block as the run allows.
    let written: Vec<usize> = (0..uses.len()).filter(|&i| uses[i].writable).collect();
    let addrs: Vec<&str> = written.iter().map(|&i| uses[i].address.as_str()).collect();
    let (cur, cur_raw) = rpc.result("getMultipleAccounts", json!([addrs, {"encoding": "base64", "commitment": "finalized", "minContextSlot": slot}]), &format!("{slot}-{}", f.index), true)?;
    let context_slot = cur["context"]["slot"].as_u64();
    let signature = b58(&tx.signatures[0][..]);

    let mut accounts = Vec::new();
    let mut checks_ok = true;
    let mut history_refused: Option<String> = None;
    let mut token_fields: std::collections::BTreeMap<usize, (String, String)> = std::collections::BTreeMap::new();
    for (n, &i) in written.iter().enumerate() {
        let address = uses[i].address.as_str();
        let meta_pre = pre_bal[i].as_u64().ok_or("preBalances too short")?;
        let meta_post = post_bal[i].as_u64().ok_or("postBalances too short")?;
        let tok_pre = pre_tok.get(&i).map(|t| t.2);
        let tok_post = post_tok.get(&i).map(|t| t.2);

        // The current image is the post-state when no transaction touched the account since.
        let current = image(&cur["value"][n])?;
        let (sigs, sig_raw) = rpc.result("getSignaturesForAddress", json!([address, {"commitment": "finalized", "limit": 20, "minContextSlot": slot}]), &format!("{address}-after-{slot}"), true)?;
        let list = sigs.as_array().map(Vec::as_slice).unwrap_or_default();
        let ours = list.iter().position(|s| s["signature"].as_str() == Some(signature.as_str()));
        // Transactions after the transfer and no later than the read: in later slots from the
        // signature list, in the transfer's own slot from the block, where the order is known.
        let later: Vec<Value> = list[..ours.unwrap_or(list.len())]
            .iter()
            .filter(|s| s["slot"].as_u64().is_some_and(|x| x > slot && Some(x) <= context_slot))
            .map(|s| json!({"signature": s["signature"], "slot": s["slot"]}))
            .collect();
        let same_block: Vec<usize> = in_block_after(&b, f.index, address)?;
        let post = current.filter(|_| ours.is_some() && later.is_empty() && same_block.is_empty());
        let since = json!({
            "before_read": later, "later_in_same_block": same_block, "transfer_listed": ours.is_some(),
            "raw_response": sig_raw.file_name().and_then(|n| n.to_str()),
        });
        let Some(post) = post else {
            checks_ok = false;
            accounts.push(json!({"address": address, "account_index": i, "roles": role(i), "post": {"status": "not observed: the account changed after the transfer, or the transfer is not among its 20 newest signatures"}, "signatures_since": since}));
            continue;
        };
        let post_agree = json!({
            "lamports_equal_meta_post": post.lamports == meta_post,
            "token_amount_equal_meta_post": tok_post.map(|t| Some(t) == post.token_amount()),
        });
        checks_ok &= post_agree.as_object().unwrap().values().all(|v| v != false);
        let post_img = post.lattice(address)?;
        if let Ok(t) = wire::token_account(&post.data) {
            token_fields.insert(i, (b58(t.mint), b58(t.owner)));
        }

        // The pre-state: the post image with the two fields a Transfer changes set to the block's
        // pre values. Lamports are image bytes 0..8; a token amount is data bytes 64..72, image 72..80.
        let mut data = post.data.clone();
        if let Some(t) = tok_pre {
            data[wire::TOKEN_AMOUNT].copy_from_slice(&t.to_le_bytes());
        }
        let pre = Image { lamports: meta_pre, data, owner: post.owner.clone(), executable: post.executable };
        let pre_img = pre.lattice(address)?;

        // Route 1, when the plan serves it.
        let history = match &history_refused {
            Some(reason) => json!({"status": reason}),
            None => {
                let pre_q = if f.index > 0 { json!({"slot": slot, "transactionIndex": f.index - 1}) } else { json!({"slot": slot - 1}) };
                match historical(rpc, address, pre_q, &format!("{address}-{slot}-{}-pre", f.index))? {
                    Err(reason) => {
                        history_refused = Some(reason.clone());
                        json!({"status": reason})
                    }
                    Ok((h_pre, h_pre_src)) => {
                        let (h_post, h_post_src) = historical(rpc, address, json!({"slot": slot, "transactionIndex": f.index}), &format!("{address}-{slot}-{}-post", f.index))?
                            .map_err(|r| format!("{address}: pre-state served, post-state refused: {r}"))?;
                        let eq = |h: &Option<Image>, img: &[u8]| -> Result<bool, String> { Ok(h.as_ref().map(|h| h.lattice(address)).transpose()?.as_deref() == Some(img)) };
                        let (pre_eq, post_eq) = (eq(&h_pre, &pre_img)?, eq(&h_post, &post_img)?);
                        checks_ok &= pre_eq && post_eq;
                        json!({"status": "served", "pre_source": h_pre_src, "post_source": h_post_src, "pre_equals_reconstructed": pre_eq, "post_equals_current": post_eq})
                    }
                }
            }
        };
        accounts.push(json!({
            "address": address,
            "account_index": i,
            "roles": role(i),
            "signer": uses[i].signer,
            "writable": true,
            "meta": {"lamports_pre": meta_pre, "lamports_post": meta_post, "token_amount_pre": tok_pre, "token_amount_post": tok_post},
            "post": {
                "status": "observed: getMultipleAccounts at the context slot, no transaction on the account after the transfer",
                "context_slot": context_slot,
                "raw_response": cur_raw.file_name().and_then(|n| n.to_str()),
                "agrees_with_block_meta": post_agree,
                "image": post.json(address)?,
            },
            "signatures_since": since,
            "pre": {
                "status": "reconstructed: the observed post image with lamports and the token amount set to the block's pre values",
                "lattice_image_offsets_set": ranges(&diff(&post_img, &pre_img)),
                "image": pre.json(address)?,
            },
            "historical": history,
        }));
    }
    let (src, dst, own) = (usize::from(ix.accounts[0]), usize::from(ix.accounts[1]), usize::from(ix.accounts[2]));
    let token_checks = json!({
        "same_mint": token_fields.get(&src).zip(token_fields.get(&dst)).map(|(a, b)| a.0 == b.0),
        "source_owner_is_the_signer": token_fields.get(&src).map(|a| a.1 == uses[own].address),
    });
    let readonly: Vec<Value> = (0..uses.len()).filter(|&i| !uses[i].writable).map(|i| json!({"address": uses[i].address, "account_index": i, "roles": role(i), "signer": uses[i].signer})).collect();
    let b64 = base64::engine::general_purpose::STANDARD;
    let doc = json!({
        "slot": slot,
        "parent_slot": b.value["parentSlot"],
        "blockhash": b.value["blockhash"],
        "block_time": b.value["blockTime"],
        "transaction_index": f.index,
        "signature": signature,
        "version": tx.version.name(),
        "transaction_base64": b64.encode(&f.raw),
        "message_base64": b64.encode(&f.raw[tx.message.clone()]),
        "recent_blockhash": b58(tx.blockhash),
        "fee": meta["fee"],
        "compute_units": meta["computeUnitsConsumed"],
        "log_messages": meta["logMessages"],
        "instruction": {"program": wire::TOKEN_PROGRAM, "kind": "Transfer", "amount": amount, "data_hex": hex(ix.data), "accounts": ix.accounts},
        "written_accounts": accounts,
        "readonly_accounts": readonly,
        "block_raw_response": b.raw.file_name().and_then(|n| n.to_str()),
        "token_checks": token_checks,
        "all_post_states_observed_and_consistent": checks_ok,
    });
    let p = out.join(format!("transfer-{slot}-{}.json", f.index));
    write_json(&p, &doc)?;
    println!("transfer in slot {slot}, transaction {} ({}), {amount} base units", f.index, signature);
    for a in &accounts {
        println!("  {} {}: post {}; pre bytes set {}; historical {}",
            a["address"].as_str().unwrap_or(""), a["roles"], a["post"]["status"].as_str().unwrap_or(""),
            a["pre"]["lattice_image_offsets_set"], a["historical"]["status"]);
    }
    println!("  every post-state observed and equal to the block's balances: {checks_ok}");
    println!("  wrote {}", p.display());
    Ok(())
}
