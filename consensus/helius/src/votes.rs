//! `votes SLOT`: the tower votes that name SLOT, read from the blocks that carry them, and the
//! bank hash they give it.
//!
//! Under TowerBFT a validator votes by transaction: a Vote program instruction whose last
//! lockout is the slot voted on and whose `hash` is that slot's bank hash (`TowerSync` adds the
//! slot's block id). Those transactions land in the following blocks, so `getBlock` on SLOT and
//! the produced slots after it (`getBlocks`) yields them with their exact signed message bytes.
//! The scan reads at most 64 blocks after SLOT and stops earlier once two thirds of the stake has
//! voted directly for SLOT, or once 16 consecutive blocks add no direct voter.
//!
//! Mainnet moved to Alpenglow at slot 459,652,999 (the block of the certificate
//! `getAgGenesisCert` returns): since then validators vote with BLS messages sent to each other,
//! not transactions, and blocks hold no votes. So for a slot after the migration this finds
//! nothing, and RPC gives no bank hash for it. The migration block itself is the last slot whose
//! bank hash the chain records in votes, and the tower votes for it carry the block id the
//! genesis certificate signs; this subcommand compares the two when SLOT is that block.
//!
//! Stake is `getVoteAccounts` at the time of the run: the stake of the current epoch, which for
//! an older SLOT is not the stake of SLOT's epoch. The output says which epoch it used.

use crate::block::{self, write_json, Block};
use crate::rpc::Rpc;
use crate::wire::{self, b58, hex};
use base64::Engine;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// One decoded vote instruction that names SLOT or its parent.
struct Vote {
    landed: u64,
    index: usize,
    vote_account: String,
    authority: String,
    signer_ok: bool,
    tower: wire::TowerVote,
    signature: String,
    message_b64: String,
}

impl Vote {
    fn json(&self) -> Value {
        let t = &self.tower;
        json!({
            "landed_in_slot": self.landed,
            "transaction_index": self.index,
            "vote_account": self.vote_account,
            "vote_authority": self.authority,
            "authority_signed": self.signer_ok,
            "variant": t.variant,
            "root": t.root,
            "lockouts": t.lockouts.iter().map(|l| [l.slot, u64::from(l.confirmations)]).collect::<Vec<_>>(),
            "bank_hash": b58(&t.hash),
            "bank_hash_hex": hex(&t.hash),
            "block_id": t.block_id.map(|b| b58(&b)),
            "timestamp": t.timestamp,
            "switch_proof_hash": t.switch_hash.map(|h| b58(&h)),
            "signature": self.signature,
            "message_base64": self.message_b64,
        })
    }
}

/// Every vote instruction in a block, decoded; other Vote program variants are counted.
fn votes_in(b: &Block, other_variants: &mut BTreeMap<u32, usize>) -> Result<Vec<Vote>, String> {
    let b64 = base64::engine::general_purpose::STANDARD;
    let mut out = Vec::new();
    for it in block::transactions(&b.value)? {
        if !it.meta["err"].is_null() {
            continue;
        }
        let tx = wire::parse_tx(&it.raw).map_err(|e| format!("slot {} transaction {}: {e}", b.slot, it.index))?;
        let uses = block::accounts_of(&tx, it.meta);
        for ix in &tx.instructions {
            if uses.get(usize::from(ix.program)).map(|u| u.address.as_str()) != Some(wire::VOTE_PROGRAM) {
                continue;
            }
            let tower = match wire::decode_vote(ix.data).map_err(|e| format!("slot {} transaction {}: {e}", b.slot, it.index))? {
                Ok(t) => t,
                Err(tag) => {
                    *other_variants.entry(tag).or_default() += 1;
                    continue;
                }
            };
            let acct = |k: usize| ix.accounts.get(k).and_then(|&i| uses.get(usize::from(i)));
            let (Some(va), Some(auth)) = (acct(0), acct(1)) else {
                return Err(format!("slot {} transaction {}: vote instruction with fewer than two accounts", b.slot, it.index));
            };
            out.push(Vote {
                landed: b.slot,
                index: it.index,
                vote_account: va.address.clone(),
                authority: auth.address.clone(),
                signer_ok: auth.signer,
                tower,
                signature: b58(&tx.signatures[0][..]),
                message_b64: b64.encode(&it.raw[tx.message.clone()]),
            });
        }
    }
    Ok(out)
}

/// Stake per vote account now, and the total (`getVoteAccounts`, current and delinquent).
fn stakes(rpc: &mut Rpc) -> Result<(BTreeMap<String, u64>, u64, std::path::PathBuf), String> {
    let (v, raw) = rpc.result("getVoteAccounts", json!([{"commitment": "finalized"}]), "now", true)?;
    let mut map = BTreeMap::new();
    for side in ["current", "delinquent"] {
        for a in v[side].as_array().into_iter().flatten() {
            if let (Some(k), Some(s)) = (a["votePubkey"].as_str(), a["activatedStake"].as_u64()) {
                map.insert(k.to_owned(), s);
            }
        }
    }
    let total = map.values().sum();
    Ok((map, total, raw))
}

#[derive(Default)]
struct Tally {
    voters: BTreeSet<String>,
    authorities: BTreeSet<String>,
    stake: u64,
    block_ids: BTreeMap<String, u64>,
}

fn tally(direct: &BTreeMap<String, Vote>, stake: &BTreeMap<String, u64>) -> BTreeMap<String, Tally> {
    let mut by_hash: BTreeMap<String, Tally> = BTreeMap::new();
    for (va, v) in direct {
        let s = stake.get(va).copied().unwrap_or(0);
        let t = by_hash.entry(b58(&v.tower.hash)).or_default();
        t.voters.insert(va.clone());
        t.authorities.insert(v.authority.clone());
        t.stake += s;
        if let Some(id) = v.tower.block_id {
            *t.block_ids.entry(b58(&id)).or_default() += s;
        }
    }
    by_hash
}

fn tally_json(by_hash: &BTreeMap<String, Tally>, total: u64) -> Value {
    Value::Array(by_hash.iter().map(|(h, t)| json!({
        "bank_hash": h,
        "voters": t.voters.len(),
        "distinct_signing_authorities": t.authorities.len(),
        "stake": t.stake,
        "fraction_of_total": t.stake as f64 / total.max(1) as f64,
        "at_least_two_thirds": 3 * u128::from(t.stake) >= 2 * u128::from(total),
        "block_ids_by_stake": t.block_ids,
    })).collect())
}

pub fn run(rpc: &mut Rpc, out: &Path, slot: &str) -> Result<(), String> {
    let slot: u64 = slot.parse().map_err(|_| format!("votes: {slot} is not a slot"))?;
    let (genesis, genesis_raw) = rpc.result("getAgGenesisCert", json!([]), "now", true)?;
    let (stake, total, stake_raw) = stakes(rpc)?;
    let (epoch, _) = rpc.result("getEpochInfo", json!([{"commitment": "finalized"}]), "now", true)?;
    let head = block::fetch(rpc, slot)?.ok_or_else(|| format!("slot {slot} has no block"))?;
    let parent = head.value["parentSlot"].as_u64().ok_or("getBlock: no parentSlot")?;
    let header = json!({
        "slot": slot, "parent_slot": parent,
        "blockhash": head.value["blockhash"], "previous_blockhash": head.value["previousBlockhash"],
        "block_height": head.value["blockHeight"], "block_time": head.value["blockTime"],
        "signature_count": block::signature_count(&head)?,
    });

    let mut other_variants = BTreeMap::new();
    let mut direct: BTreeMap<String, Vote> = BTreeMap::new();
    let mut direct_parent: BTreeMap<String, Vote> = BTreeMap::new();
    let mut rooted: BTreeSet<String> = BTreeSet::new();
    let mut later: BTreeSet<String> = BTreeSet::new();
    let mut scanned = vec![slot];
    let mut raws = vec![head.raw.file_name().and_then(|n| n.to_str()).unwrap_or("").to_owned()];
    let mut idle = 0;
    // The produced slots among the 64 after SLOT, fetched one at a time until the scan stops.
    let mut pending = block::produced_from(rpc, slot + 1)?.into_iter();
    let mut current = Some(head);
    while let Some(b) = current.take() {
        let before = direct.len();
        for v in votes_in(&b, &mut other_variants)? {
            let last = v.tower.last_slot();
            if v.tower.root.is_some_and(|r| r >= slot) {
                rooted.insert(v.vote_account.clone());
            }
            match last {
                Some(l) if l == slot => {
                    direct.entry(v.vote_account.clone()).or_insert(v);
                }
                Some(l) if l == parent => {
                    direct_parent.entry(v.vote_account.clone()).or_insert(v);
                }
                Some(l) if l > slot => {
                    later.insert(v.vote_account.clone());
                }
                _ => {}
            }
        }
        drop(b);
        idle = if direct.len() == before { idle + 1 } else { 0 };
        let direct_stake: u64 = direct.keys().map(|k| stake.get(k).copied().unwrap_or(0)).sum();
        if 3 * u128::from(direct_stake) >= 2 * u128::from(total) || idle >= 16 {
            break;
        }
        for s in pending.by_ref() {
            if let Some(nb) = block::fetch(rpc, s)? {
                scanned.push(s);
                raws.push(nb.raw.file_name().and_then(|n| n.to_str()).unwrap_or("").to_owned());
                current = Some(nb);
                break;
            }
        }
    }

    let by_hash = tally(&direct, &stake);
    let by_hash_parent = tally(&direct_parent, &stake);
    let gslot = genesis["block"]["slot"].as_u64();
    let gid: Option<[u8; 32]> = genesis["block"]["blockId"].as_array().and_then(|a| {
        let v: Vec<u8> = a.iter().filter_map(|x| x.as_u64().map(|x| x as u8)).collect();
        v.try_into().ok()
    });
    let genesis_check = (gslot == Some(slot)).then(|| {
        let gid = gid.map(|g| b58(&g));
        let agree: u64 = by_hash.values().flat_map(|t| t.block_ids.iter()).filter(|(id, _)| Some(*id) == gid.as_ref()).map(|(_, s)| s).sum();
        json!({"certificate_block_id": gid, "stake_of_direct_votes_naming_it": agree})
    });
    // The highest-stake direct voters' complete records, for checking in.
    let mut ranked: Vec<&Vote> = direct.values().collect();
    ranked.sort_by_key(|v| std::cmp::Reverse(stake.get(&v.vote_account).copied().unwrap_or(0)));
    let summary = json!({
        "block": header,
        "stake_source": {
            "method": "getVoteAccounts (finalized), activatedStake of current and delinquent",
            "epoch": epoch["epoch"], "absolute_slot_at_read": epoch["absoluteSlot"],
            "note": "stake of the epoch at the time of the run, not of SLOT's epoch when they differ",
            "raw_response": stake_raw.file_name().and_then(|n| n.to_str()),
        },
        "total_stake": total,
        "blocks_scanned": scanned,
        "raw_responses": raws,
        "direct_voters": direct.len(),
        "direct_votes_by_bank_hash": tally_json(&by_hash, total),
        "parent_direct_votes_by_bank_hash": tally_json(&by_hash_parent, total),
        "voters_whose_root_reached_slot": rooted.len(),
        "voters_seen_only_voting_later_slots": later.difference(&direct.keys().cloned().collect()).count(),
        "other_vote_program_variants": other_variants,
        "alpenglow_genesis_certificate": {
            "slot": gslot, "block_id": gid.map(|g| b58(&g)),
            "raw_response": genesis_raw.file_name().and_then(|n| n.to_str()),
        },
        "genesis_block_id_check": genesis_check,
        "top_voters": ranked.iter().take(4).map(|v| {
            let mut j = v.json();
            j["stake"] = json!(stake.get(&v.vote_account));
            j
        }).collect::<Vec<_>>(),
    });
    let mut full = summary.clone();
    full["direct_votes"] = Value::Array(direct.values().map(Vote::json).collect());
    full["parent_direct_votes"] = Value::Array(direct_parent.values().map(Vote::json).collect());
    let sp = out.join(format!("votes-{slot}.json"));
    let fp = out.join(format!("votes-{slot}-all.json"));
    write_json(&sp, &summary)?;
    write_json(&fp, &full)?;
    println!("votes on slot {slot} (parent {parent}), {} blocks scanned", scanned.len());
    for (h, t) in &by_hash {
        println!("  bank hash {h}: {} voters, stake {} of {} ({:.4})", t.voters.len(), t.stake, total, t.stake as f64 / total.max(1) as f64);
    }
    for (h, t) in &by_hash_parent {
        println!("  parent bank hash {h}: {} voters, stake {}", t.voters.len(), t.stake);
    }
    if let Some(g) = &summary["genesis_block_id_check"].as_object() {
        println!("  genesis certificate block id {}: named by direct votes holding stake {}", g["certificate_block_id"], g["stake_of_direct_votes_naming_it"]);
    }
    println!("  wrote {} and {}", sp.display(), fp.display());
    Ok(())
}
