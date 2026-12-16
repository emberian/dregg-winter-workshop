// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The public native inference client deposits (97) and its sponsor closes
//! PayWord (102) directly. Rebuild only those missing public commitments.
//! A complete suffix must produce the actual pool root before publication.
use super::*;
use dreggference_wire::coreceipt_flash::{accounts, ix, SettleOrRefundPool5PayWordArgs};

#[derive(Default)]
struct Appends {
    leaves: Vec<[u8; 32]>,
    spent: Vec<[u8; 32]>,
}

/// Both producers use top-level instructions with static program and pool keys.
/// The collection transaction can include a verifier crank before opcode 102.
fn decode(cfg: &DevnetConfig, sig: &str, slot: u64, tx: &Value) -> Result<Appends, String> {
    if tx["slot"].as_u64() != Some(slot)
        || tx["transaction"]["signatures"][0] != sig
        || tx.pointer("/meta/err") != Some(&Value::Null)
    {
        return Err("missing, failed or mismatched pool transaction".into());
    }
    let msg = &tx["transaction"]["message"];
    let keys = msg["accountKeys"].as_array().ok_or("missing static keys")?;
    let account =
        |i: &Value| -> Option<&str> { keys.get(usize::try_from(i.as_u64()?).ok()?)?.as_str() };
    let mut result = Appends::default();
    let instructions = msg["instructions"]
        .as_array()
        .ok_or("missing public instructions")?;
    for ix in instructions {
        if account(&ix["programIdIndex"]) != Some(cfg.dreggfi_program_id.as_str()) {
            continue;
        }
        let raw = bs58::decode(ix["data"].as_str().ok_or("missing instruction bytes")?)
            .into_vec()
            .map_err(|e| e.to_string())?;
        let Some((&op, body)) = raw.split_first() else {
            continue;
        };
        let targets_pool = |at: usize| account(&ix["accounts"][at]) == Some(cfg.pool5_pda.as_str());
        match op {
            ix::DEPOSIT_POOL5_NOTE if targets_pool(accounts::DEPOSIT_POOL5) => {
                let deposit = DepositPool5NoteArgs::decode(body).ok_or("invalid native deposit")?;
                result.leaves.push(deposit.note.commitment());
            }
            ix::SETTLE_OR_REFUND_POOL5_PAYWORD if targets_pool(accounts::PAYWORD_POOL5) => {
                let close =
                    SettleOrRefundPool5PayWordArgs::decode(body).ok_or("invalid PayWord close")?;
                result.spent.push(close.nullifier);
                for cm in [close.payee_proceeds_cm, close.payer_refund_cm] {
                    if cm != [0; 32] {
                        result.leaves.push(cm);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(result)
}

fn suffix(cfg: &DevnetConfig, endpoint: &str, missing: usize) -> Result<Vec<Appends>, String> {
    let mut before = None::<String>;
    let mut batches = Vec::new();
    let mut found = 0;
    let mut seen = BTreeSet::new();
    // Fetch newest first, skipping failed attempts. Never import a partial transaction.
    while found < missing {
        let mut opts = json!({"limit": (missing - found + 4).min(1000), "commitment":"confirmed"});
        if let Some(sig) = &before {
            opts["before"] = json!(sig);
        }
        let page = rpc_raw_call(
            endpoint,
            "getSignaturesForAddress",
            json!([cfg.pool5_pda, opts]),
        )?;
        let entries = page.as_array().ok_or("invalid pool signature list")?;
        if entries.is_empty() {
            return Err(format!(
                "RPC history contains only {found} of {missing} missing commitments"
            ));
        }
        for entry in entries {
            let sig = entry["signature"]
                .as_str()
                .ok_or("missing history signature")?;
            if !seen.insert(sig.to_owned()) {
                return Err("duplicate transaction in pool history".into());
            }
            before = Some(sig.to_string());
            if entry.get("err") != Some(&Value::Null) {
                continue;
            }
            let slot = entry["slot"].as_u64().ok_or("missing history slot")?;
            let tx = rpc_raw_call(
                endpoint,
                "getTransaction",
                json!([
                    sig, {"encoding":"json", "commitment":"confirmed", "maxSupportedTransactionVersion":1}
                ]),
            )?;
            let data = decode(cfg, sig, slot, &tx)?;
            if data.leaves.is_empty() {
                return Err(format!(
                    "unrecognized pool append at {sig}, retaining current ledger"
                ));
            }
            found += data.leaves.len();
            batches.push((slot, sig.to_string(), data));
            if found >= missing {
                break;
            }
        }
    }
    if found != missing {
        return Err("pool suffix would split an external transaction".into());
    }
    batches.reverse();
    // RPC signature lists are not ordered within a slot. Use that block's
    // execution order, and still require the reconstructed root below.
    for group in batches.chunk_by_mut(|a, b| a.0 == b.0) {
        if group.len() <= 1 {
            continue;
        }
        let block = rpc_raw_call(
            endpoint,
            "getBlock",
            json!([
                group[0].0, {"transactionDetails":"signatures", "commitment":"confirmed", "rewards":false, "maxSupportedTransactionVersion":1}
            ]),
        )?;
        let order = block["signatures"]
            .as_array()
            .ok_or("missing block signatures")?;
        let position = |sig: &str| order.iter().position(|s| s == sig);
        if group.iter().any(|(_, sig, _)| position(sig).is_none()) {
            return Err("pool transaction missing from confirmed block".into());
        }
        group.sort_by_key(|(_, sig, _)| position(sig));
    }
    Ok(batches.into_iter().map(|(_, _, data)| data).collect())
}

fn append<D: AsRef<[u8]>>(
    cfg: &DevnetConfig,
    ledger: &PersistedLedger,
    pool: &Pool5State<D>,
    changes: Vec<Appends>,
) -> Result<PersistedLedger, String> {
    let mut candidate = ledger.clone();
    for group in changes {
        for cm in group.leaves {
            candidate.leaves.push(LeafEntry {
                leaf_index: candidate.leaves.len() as u32,
                note_cm_hex: hex_encode(&cm),
                discovery_v3: None,
            });
        }
        for nf in group.spent {
            let marker = hex_encode(&nf);
            if candidate.spent_nullifiers_hex.contains(&marker) {
                return Err("replayed external PayWord nullifier".into());
            }
            candidate.spent_nullifiers_hex.push(marker);
        }
    }
    let (tree, _, _) = replay_leaf_entries(cfg, &candidate.leaves, LeafTree::Pool5L1)?;
    check_pool5_mirror_parity(pool, &tree)?;
    Ok(candidate)
}

/// Return a complete checked replacement or nothing. Never replace existing
/// delivery pairs or import a note opening from a transaction into the ledger.
pub(super) fn recover<D: AsRef<[u8]>>(
    cfg: &DevnetConfig,
    endpoint: &str,
    ledger: &PersistedLedger,
    pool: &Pool5State<D>,
) -> Result<Option<PersistedLedger>, String> {
    let missing = (pool.next_leaf_index() as usize)
        .checked_sub(ledger.leaves.len())
        .ok_or("pool snapshot older than local mirror")?;
    if missing == 0 {
        return Ok(None);
    }
    let changes = suffix(cfg, endpoint, missing)?;
    Ok(Some(append(cfg, ledger, pool, changes)?))
}

pub(super) fn refresh(st: &mut DaemonState) -> Result<(), String> {
    if !st.submit_deposits_onchain || st.reconciliation.is_some() {
        return Ok(());
    }
    let raw = load_checked_pool(&st.rpc, &st.cfg)?;
    let pool = Pool5State::load(raw).ok_or("invalid DRGPOOL5 account")?;
    pool_deployment::check_identity(&st.cfg, &pool)?;
    if let Some(candidate) = recover(&st.cfg, st.rpc.rpc_url(), &st.ledger, &pool)? {
        let (tree, known_roots, clean_assoc) =
            replay_leaf_entries(&st.cfg, &candidate.leaves, LeafTree::Pool5L1)?;
        let spent = candidate
            .spent_nullifiers_hex
            .iter()
            .map(|nf| hex_decode_fixed::<32>(nf))
            .collect::<Result<BTreeSet<_>, _>>()?;
        write_ledger_atomic(&st.state_dir, &candidate)?;
        st.tree = tree;
        st.known_roots = known_roots;
        st.clean_assoc = clean_assoc;
        st.spent_nullifiers = spent;
        st.ledger = candidate;
    }
    check_pool5_mirror_parity(&pool, &st.tree)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fresh_pool_native_deposit_and_payword_after_browser_leaves() {
        let (_dir, state) = super::super::tests::test_daemon_state();
        let mut st = state.lock().unwrap();
        let mut pool = super::super::tests::onchain_pool5_stand_in();
        let existing = [27; 32];
        st.record_leaf(existing).unwrap();
        pool.insert_leaf(existing).unwrap();
        let note = DrgPool5Note::standard([0; 32], 13, [9; 32], [8; 24]);
        let deposit = DepositPool5NoteArgs { note, decimals: 9 };
        pool.insert_leaf(note.commitment()).unwrap();
        let close = SettleOrRefundPool5PayWordArgs {
            pool_root: pool.current_root(),
            nullifier: [7; 32],
            payee_proceeds_cm: [3; 32],
            payer_refund_cm: [4; 32],
            expiry_slot: 99,
            settle_mode: 0,
            memo_hash: [1; 32],
        };
        pool.insert_leaf(close.payee_proceeds_cm).unwrap();
        pool.insert_leaf(close.payer_refund_cm).unwrap();
        let cfg = &st.cfg;
        let tx = |sig: &str, data: &[u8], accounts: &[u8]| {
            json!({
                "slot":12, "meta":{"err":null},
                "transaction":{"signatures":[sig],"message":{
                    "accountKeys":[cfg.dreggfi_program_id, cfg.pool5_pda, cfg.dsig_verifier_program_id],
                    "instructions":[{"programIdIndex":2},{"programIdIndex":0,"accounts":accounts,
                        "data":bs58::encode(data).into_string()}]
                }}
            })
        };
        let one = tx("fund", &deposit.encode_bytes(), &[2, 1]);
        let two = tx("close", &close.encode_bytes(), &[2, 2, 1]);
        let a = || decode(cfg, "fund", 12, &one).unwrap();
        let b = || decode(cfg, "close", 12, &two).unwrap();
        assert!(append(cfg, &st.ledger, &pool, vec![b(), a()]).is_err());
        assert!(decode(cfg, "other", 12, &one).is_err());
        let candidate = append(cfg, &st.ledger, &pool, vec![a(), b()]).unwrap();
        assert_eq!(candidate.leaves.len(), 4);
        assert_eq!(
            candidate.spent_nullifiers_hex,
            [hex_encode(&close.nullifier)]
        );
        assert_eq!(st.ledger.leaves.len(), 1);
        assert!(append(cfg, &candidate, &pool, vec![b()]).is_err());
    }
}
