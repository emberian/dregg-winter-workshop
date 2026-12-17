// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rebuild the `DRGPOOL5` ledger the relay lacks from the pool's public history, so a relay that
//! lost its ledger, or a second relay that starts on an empty one, reaches the pool's root from
//! chain data alone. Every append logs its leaf, every spent marker its nullifier, and the relay
//! publishes every encrypted pair and delivery before the spend that needs it
//! (`dreggference_node::pool5_events`). The rebuilt ledger is published only if its root is the
//! pool's.
use super::*;
use dreggference_node::pool5_events::{assemble, read_pool_tx, PoolIx, PoolTx, TxAppends};

/// A `getTransaction` reply as the events reader takes it, keys resolved through any lookup
/// tables the transaction loaded.
fn pool_tx(sig: &str, tx: &Value) -> Result<PoolTx, String> {
    if tx["transaction"]["signatures"][0] != sig || tx.pointer("/meta/err") != Some(&Value::Null) {
        return Err(format!("missing, failed or mismatched pool transaction {sig}"));
    }
    let msg = &tx["transaction"]["message"];
    let mut keys = Vec::new();
    for list in [&msg["accountKeys"], &tx["meta"]["loadedAddresses"]["writable"], &tx["meta"]["loadedAddresses"]["readonly"]] {
        for key in list.as_array().into_iter().flatten() {
            keys.push(Address::from_str(key.as_str().ok_or("non-string account key")?).map_err(|e| e.to_string())?);
        }
    }
    let key = |i: &Value| -> Result<Address, String> {
        keys.get(i.as_u64().ok_or("bad account index")? as usize).copied().ok_or_else(|| "account index out of range".into())
    };
    let mut instructions = Vec::new();
    for ix in msg["instructions"].as_array().ok_or("missing instructions")? {
        instructions.push(PoolIx {
            program: key(&ix["programIdIndex"])?,
            accounts: ix["accounts"].as_array().ok_or("missing instruction accounts")?.iter().map(key).collect::<Result<_, _>>()?,
            data: bs58::decode(ix["data"].as_str().ok_or("missing instruction bytes")?).into_vec().map_err(|e| e.to_string())?,
        });
    }
    let logs = tx.pointer("/meta/logMessages").and_then(Value::as_array).ok_or("missing log messages")?
        .iter().filter_map(|l| l.as_str().map(str::to_owned)).collect();
    Ok(PoolTx { signature: sig.to_owned(), instructions, logs })
}

fn get_transaction(endpoint: &str, sig: &str) -> Result<Value, String> {
    rpc_raw_call(endpoint, "getTransaction",
        json!([sig, {"encoding":"json", "commitment":"confirmed", "maxSupportedTransactionVersion":1}]))
}

/// Frames that `writer` published for `memo_hash`, found through its memo buffer's history.
fn published_frames(cfg: &DevnetConfig, endpoint: &str, writer: &Address, memo_hash: &[u8; 32]) -> Result<Option<Vec<Vec<u8>>>, String> {
    let program = Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let pool_id = hex_decode_fixed::<32>(&cfg.pool_id_hex)?;
    let buffer = dreggference_sdk::pool5_memo::pool5_memo_pda(&program, &pool_id, writer, memo_hash).0;
    let history = rpc_raw_call(endpoint, "getSignaturesForAddress",
        json!([buffer.to_string(), {"limit": 32, "commitment": "confirmed"}]))?;
    for entry in history.as_array().ok_or("invalid memo buffer history")? {
        if entry.get("err") != Some(&Value::Null) {
            continue;
        }
        let sig = entry["signature"].as_str().ok_or("missing memo signature")?;
        let read = read_pool_tx(&pool_tx(sig, &get_transaction(endpoint, sig)?)?, &program)?;
        if let Some((_, frames)) = read.memos.into_iter().find(|(h, _)| h == memo_hash) {
            return Ok(Some(frames));
        }
    }
    Ok(None)
}

/// Pool transactions, newest first, until they hold the `missing` newest leaves.
fn suffix(cfg: &DevnetConfig, endpoint: &str, missing: usize) -> Result<Vec<TxAppends>, String> {
    let program = Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let mut before = None::<String>;
    let mut found = 0;
    let mut seen = BTreeSet::new();
    let mut txs = Vec::new();
    while found < missing {
        let mut opts = json!({"limit": 1000, "commitment": "confirmed"});
        if let Some(sig) = &before {
            opts["before"] = json!(sig);
        }
        let page = rpc_raw_call(endpoint, "getSignaturesForAddress", json!([cfg.pool5_pda, opts]))?;
        let entries = page.as_array().ok_or("invalid pool signature list")?;
        if entries.is_empty() {
            return Err(format!("RPC history holds only {found} of {missing} missing leaves"));
        }
        for entry in entries {
            let sig = entry["signature"].as_str().ok_or("missing history signature")?;
            if !seen.insert(sig.to_owned()) {
                return Err("duplicate transaction in pool history".into());
            }
            before = Some(sig.to_owned());
            if entry.get("err") != Some(&Value::Null) {
                continue;
            }
            let read = read_pool_tx(&pool_tx(sig, &get_transaction(endpoint, sig)?)?, &program)?;
            found += read.leaves.len();
            txs.push(read);
            if found >= missing {
                break;
            }
        }
    }
    Ok(txs)
}

/// The ledger with `txs` appended from its current end, checked against the pool's root.
fn append<D: AsRef<[u8]>>(
    cfg: &DevnetConfig,
    ledger: &PersistedLedger,
    pool: &Pool5State<D>,
    txs: &[TxAppends],
    published: &dreggference_node::pool5_events::Published<'_>,
) -> Result<PersistedLedger, String> {
    let mut candidate = ledger.clone();
    let rebuilt = assemble(txs, candidate.leaves.len() as u32, published)?;
    for cm in rebuilt.leaves {
        candidate.leaves.push(LeafEntry {
            leaf_index: candidate.leaves.len() as u32,
            note_cm_hex: hex_encode(&cm),
            discovery_v3: None,
        });
    }
    for pair in rebuilt.pairs {
        let record = Box::new(DiscoveryPair {
            tx_signature: pair.tx_signature,
            memo_hash: hex_encode(&pair.memo_hash),
            memos: pair.frames.map(|f| BASE64.encode(f)),
            atomic_swap: pair.atomic_swap,
        });
        // The sender chose these frames and the proof binds only their hash; publication is open
        // to anyone. A pair that is not two v3 frames leaves its outputs undiscoverable, but its
        // leaves are already in place above: recovery goes on without it rather than stopping.
        match record.validate(None) {
            Ok(()) => candidate.leaves[pair.first as usize].discovery_v3 = Some(record),
            Err(e) => eprintln!("recovery: leaves {} and {} keep no discovery pair: {e}", pair.first, pair.first + 1),
        }
    }
    for memo in rebuilt.deliveries {
        let memo = BASE64.encode(memo);
        if !candidate.drgdisc2_memos_b64.contains(&memo) {
            candidate.drgdisc2_memos_b64.push(memo);
        }
    }
    for nf in rebuilt.nullifiers {
        let marker = hex_encode(&nf);
        if !candidate.spent_nullifiers_hex.contains(&marker) {
            candidate.spent_nullifiers_hex.push(marker);
        }
    }
    let (tree, _, _) = replay_leaf_entries(cfg, &candidate.leaves)?;
    check_pool5_mirror_parity(pool, &tree)?;
    Ok(candidate)
}

/// Return a complete checked replacement or nothing. Never replace existing delivery records.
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
    let txs = suffix(cfg, endpoint, missing)?;
    let published = |writer: &Address, hash: &[u8; 32]| published_frames(cfg, endpoint, writer, hash);
    Ok(Some(append(cfg, ledger, pool, &txs, &published)?))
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
            replay_leaf_entries(&st.cfg, &candidate.leaves)?;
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
    use dreggference_wire::pool5_joinsplit::POOL5_JS_DISCOVERY_EVENT_TAG;
    use dreggference_wire::pool5_memo::{memo_content, POOL5_LEAF_EVENT_TAG, POOL5_MEMO_EVENT_TAG, POOL5_NULLIFIER_EVENT_TAG};

    /// An empty ledger is rebuilt from `getTransaction` replies alone: leaves, spent markers,
    /// the published pair at its logged place and a one-frame delivery; the root must be the
    /// pool's, so a missing or misplaced append is refused.
    #[test]
    fn an_empty_ledger_is_rebuilt_from_the_logs() {
        let (_dir, state) = super::super::tests::test_daemon_state();
        let st = state.lock().unwrap();
        let cfg = &st.cfg;
        let mut pool = super::super::tests::onchain_pool5_stand_in();
        let pair = super::super::tests::fixture_pair();
        let frames: Vec<Vec<u8>> = pair.memos.iter().map(|m| BASE64.decode(m).unwrap()).collect();
        let memo_hash = hex_decode_fixed::<32>(&pair.memo_hash).unwrap();
        let delivery = vec![0x77u8; 64];
        let delivery_hash = dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash(&[&delivery]);
        for cm in [[0x10; 32], [0x31; 32], [0x32; 32]] {
            pool.insert_leaf(cm).unwrap();
        }
        let relayer = Keypair::new().pubkey().to_string();
        let data = |fields: &[&[u8]]| format!("Program data: {}",
            fields.iter().map(|f| BASE64.encode(f)).collect::<Vec<_>>().join(" "));
        let tx = |sig: &str, opcode: u8, events: Vec<String>| {
            let mut logs = vec![format!("Program {} invoke [1]", cfg.dreggfi_program_id)];
            logs.extend(events);
            logs.push(format!("Program {} success", cfg.dreggfi_program_id));
            json!({
                "slot": 40, "meta": {"err": null, "logMessages": logs, "loadedAddresses": {"writable": [], "readonly": []}},
                "transaction": {"signatures": [sig], "message": {
                    "accountKeys": [cfg.dreggfi_program_id, cfg.pool5_pda, relayer],
                    "instructions": [{"programIdIndex": 0, "accounts": [2, 1], "data": bs58::encode([opcode]).into_string()}]
                }}
            })
        };
        let txs = [
            ("fund", tx("fund", 97, vec![data(&[POOL5_LEAF_EVENT_TAG, &0u32.to_le_bytes(), &[0x10; 32]])])),
            ("pub", tx("pub", 123, vec![
                data(&[POOL5_MEMO_EVENT_TAG, &memo_hash, &memo_content(&[&frames[0], &frames[1]])]),
                data(&[POOL5_MEMO_EVENT_TAG, &delivery_hash, &memo_content(&[&delivery])]),
            ])),
            ("js", tx("js", 103, vec![
                data(&[POOL5_NULLIFIER_EVENT_TAG, &[0x21; 32]]),
                data(&[POOL5_LEAF_EVENT_TAG, &1u32.to_le_bytes(), &[0x31; 32]]),
                data(&[POOL5_LEAF_EVENT_TAG, &2u32.to_le_bytes(), &[0x32; 32]]),
                data(&[POOL5_JS_DISCOVERY_EVENT_TAG, &memo_hash, &[0x31; 32], &[0x32; 32], &1u32.to_le_bytes()]),
            ])),
        ];
        let program = Address::from_str(&cfg.dreggfi_program_id).unwrap();
        let read: Vec<_> = txs.iter().map(|(sig, v)| read_pool_tx(&pool_tx(sig, v).unwrap(), &program).unwrap()).collect();
        let none = |_: &Address, _: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> { Ok(None) };
        let empty = PersistedLedger::default();
        let rebuilt = append(cfg, &empty, &pool, &read, &none).unwrap();
        assert_eq!(rebuilt.leaves.len(), 3);
        assert_eq!(rebuilt.leaves[1].discovery_v3.as_ref().unwrap().memos, pair.memos);
        assert_eq!(rebuilt.spent_nullifiers_hex, [hex_encode(&[0x21; 32])]);
        assert_eq!(rebuilt.drgdisc2_memos_b64, [BASE64.encode(&delivery)]);
        // Without the deposit the leaves do not start at 0; with one leaf too many the root differs.
        assert!(append(cfg, &empty, &pool, &read[1..], &none).is_err());
        pool.insert_leaf([0x40; 32]).unwrap();
        assert!(append(cfg, &empty, &pool, &read, &none).is_err());
        assert!(pool_tx("other", &txs[0].1).is_err());
    }
}
