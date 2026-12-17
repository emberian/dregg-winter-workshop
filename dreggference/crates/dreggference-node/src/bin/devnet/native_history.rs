// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rebuild the `DRGPOOL5` appends missing from the ledger out of the pool's public history,
//! so a relay that lost its ledger, or a second relay that never had it, reaches the actual pool
//! root from chain data alone.
//!
//! Since opcodes `122`/`123`, every append logs `DRGLEAF1 [index, commitment]`, and a relay
//! publishes the discovery frames of each JoinSplit (`103`) and of each swap's change and fee
//! (`98`) under its memo buffer address before the spend lands; the program has checked them
//! against `memo_hash`. Those frames are
//! imported as the pair's discovery record, so `/v1/sync` serves them again. Older transactions
//! are read from their instructions: deposits (`97`), private spends (`98`), PayWord closes
//! (`102`) and JoinSplits (`103`, without frames). A pre-upgrade append of any other opcode
//! cannot be read and stops recovery. A complete suffix must produce the actual pool root
//! before anything is published.
use super::*;
use dreggference_node::pool5_events::pool5_events;
use dreggference_wire::coreceipt_flash::{ix, SettleOrRefundPool5PayWordArgs, SpendPool5PrivateArgs};
use dreggference_wire::pool5::refresh::PREFIX_PROOF_BYTES;
use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;

#[derive(Default)]
struct Appends {
    /// Appended commitments in order.
    leaves: Vec<[u8; 32]>,
    /// The index the program logged for the first of them, when it logged one.
    first: Option<u32>,
    spent: Vec<[u8; 32]>,
    /// Output pairs with frames published on chain: the pair's first commitment and its record.
    pairs: Vec<([u8; 32], Box<DiscoveryPair>)>,
}

/// Frames published for `memo_hash` by `writer`, if any.
type Published<'a> = dyn Fn(&Address, &[u8; 32]) -> Result<Option<Vec<Vec<u8>>>, String> + 'a;

/// JoinSplit bodies in a `103` instruction: one, or an ordered pair, with an optional prefix.
fn joinsplits(body: &[u8]) -> Option<Vec<ExecutePool5JoinSplitArgs>> {
    let width = ExecutePool5JoinSplitArgs::BODY_LEN;
    let count = match body.len() {
        n if n == width || n == width + PREFIX_PROOF_BYTES => 1,
        n if n == 2 * width || n == 2 * width + PREFIX_PROOF_BYTES => 2,
        _ => return None,
    };
    (0..count).map(|i| ExecutePool5JoinSplitArgs::decode(&body[i * width..(i + 1) * width])).collect()
}

/// Read one confirmed pool transaction. `published` finds a JoinSplit's frames.
fn decode(cfg: &DevnetConfig, sig: &str, slot: u64, tx: &Value, published: &Published<'_>) -> Result<Appends, String> {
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
    let program = Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let mut legacy = Appends::default();
    let mut unreadable = None;
    // (writer, memo_hash, first output of the pair, atomic swap)
    let mut pairs = Vec::new();
    let instructions = msg["instructions"].as_array().ok_or("missing public instructions")?;
    for ix in instructions {
        if account(&ix["programIdIndex"]) != Some(cfg.dreggfi_program_id.as_str()) {
            continue;
        }
        let targets_pool = ix["accounts"]
            .as_array()
            .is_some_and(|a| a.iter().any(|i| account(i) == Some(cfg.pool5_pda.as_str())));
        if !targets_pool {
            continue;
        }
        let raw = bs58::decode(ix["data"].as_str().ok_or("missing instruction bytes")?)
            .into_vec()
            .map_err(|e| e.to_string())?;
        let Some((&op, body)) = raw.split_first() else { continue };
        match op {
            ix::DEPOSIT_POOL5_NOTE => {
                let deposit = DepositPool5NoteArgs::decode(body).ok_or("invalid deposit")?;
                legacy.leaves.push(deposit.note.commitment());
            }
            ix::SPEND_POOL5_PRIVATE => {
                let spend = body.get(..SpendPool5PrivateArgs::BODY_LEN)
                    .and_then(SpendPool5PrivateArgs::decode)
                    .ok_or("invalid private spend")?;
                legacy.spent.extend([spend.nf0, spend.nf1]);
                legacy.leaves.extend(spend.cm_out.into_iter().filter(|cm| *cm != [0; 32]));
                // Swap funding: the order, then the change and fee whose frames the relay published.
                if spend.memo_hash != [0; 32] && !spend.cm_out.contains(&[0; 32]) {
                    let relayer = account(&ix["accounts"][0]).ok_or("missing spend fee payer")?;
                    let relayer = Address::from_str(relayer).map_err(|e| e.to_string())?;
                    pairs.push((relayer, spend.memo_hash, spend.cm_out[1], true));
                }
            }
            ix::SETTLE_OR_REFUND_POOL5_PAYWORD => {
                let close =
                    SettleOrRefundPool5PayWordArgs::decode(body).ok_or("invalid PayWord close")?;
                legacy.spent.push(close.nullifier);
                legacy.leaves.extend(
                    [close.payee_proceeds_cm, close.payer_refund_cm].into_iter().filter(|cm| *cm != [0; 32]),
                );
            }
            ix::EXECUTE_POOL5_JOINSPLIT => {
                let relayer = account(&ix["accounts"][0]).ok_or("missing JoinSplit relayer")?;
                let relayer = Address::from_str(relayer).map_err(|e| e.to_string())?;
                for js in joinsplits(body).ok_or("invalid JoinSplit")? {
                    legacy.spent.extend([js.nf0, js.nf1]);
                    legacy.leaves.extend([js.cm_out0, js.cm_out1]);
                    pairs.push((relayer, js.memo_hash, js.cm_out0, false));
                }
            }
            // Swap settlement and cancellation append commitments held in the fill lock. Arms
            // added since (RFQ, tickets) always log their leaves.
            ix::FLASH_SETTLE_CORECEIPT_FILL | ix::CANCEL_OR_RECLAIM_CORECEIPT => unreadable = unreadable.or(Some(op)),
            _ => {}
        }
    }
    let logs: Vec<String> = match tx.pointer("/meta/logMessages") {
        Some(Value::Array(lines)) => lines.iter().filter_map(|l| l.as_str().map(str::to_owned)).collect(),
        _ => Vec::new(),
    };
    let events = pool5_events(&logs, &program)?;
    let mut result = Appends { spent: legacy.spent, ..Appends::default() };
    if let Some(&(first, _)) = events.leaves.first() {
        for (offset, (index, cm)) in events.leaves.iter().enumerate() {
            if *index as usize != first as usize + offset {
                return Err(format!("non-contiguous leaf events in {sig}"));
            }
            result.leaves.push(*cm);
        }
        result.first = Some(first);
    } else if let Some(op) = unreadable {
        return Err(format!("pre-upgrade append of opcode {op} in {sig} cannot be read from its instruction"));
    } else {
        result.leaves = legacy.leaves;
    }
    for (relayer, memo_hash, first, atomic_swap) in pairs {
        let frames = match events.memos.iter().find(|(hash, _)| *hash == memo_hash) {
            Some((_, frames)) => Some(frames.clone()),
            None => published(&relayer, &memo_hash)?,
        };
        let Some(frames) = frames else { continue };
        let memos: [String; 2] = frames
            .iter()
            .map(|f| BASE64.encode(f))
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| "a pair's publication must hold two frames")?;
        let pair = Box::new(DiscoveryPair {
            tx_signature: sig.to_owned(),
            memo_hash: hex_encode(&memo_hash),
            memos,
            atomic_swap,
        });
        pair.validate(LeafTree::Pool5L1, None)?;
        result.pairs.push((first, pair));
    }
    Ok(result)
}

/// Frames that `writer` published for `memo_hash`, found through its memo buffer's history.
fn published_frames(cfg: &DevnetConfig, endpoint: &str, writer: &Address, memo_hash: &[u8; 32]) -> Result<Option<Vec<Vec<u8>>>, String> {
    let program = Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let pool_id = hex_decode_fixed::<32>(&cfg.pool_id_hex)?;
    let buffer = dreggference_sdk::pool5_memo::pool5_memo_pda(&program, &pool_id, writer, memo_hash).0;
    let history = rpc_raw_call(
        endpoint,
        "getSignaturesForAddress",
        json!([buffer.to_string(), {"limit": 32, "commitment": "confirmed"}]),
    )?;
    for entry in history.as_array().ok_or("invalid memo buffer history")? {
        if entry.get("err") != Some(&Value::Null) {
            continue;
        }
        let sig = entry["signature"].as_str().ok_or("missing memo signature")?;
        let tx = rpc_raw_call(
            endpoint,
            "getTransaction",
            json!([sig, {"encoding":"json", "commitment":"confirmed", "maxSupportedTransactionVersion":1}]),
        )?;
        let logs: Vec<String> = tx
            .pointer("/meta/logMessages")
            .and_then(Value::as_array)
            .map(|l| l.iter().filter_map(|s| s.as_str().map(str::to_owned)).collect())
            .unwrap_or_default();
        if let Some((_, frames)) = pool5_events(&logs, &program)?.memos.into_iter().find(|(h, _)| h == memo_hash) {
            return Ok(Some(frames));
        }
    }
    Ok(None)
}

fn suffix(cfg: &DevnetConfig, endpoint: &str, missing: usize) -> Result<Vec<Appends>, String> {
    let mut before = None::<String>;
    let mut batches = Vec::new();
    let mut found = 0;
    let mut seen = BTreeSet::new();
    let published = |writer: &Address, hash: &[u8; 32]| published_frames(cfg, endpoint, writer, hash);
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
            let data = decode(cfg, sig, slot, &tx, &published)?;
            // Frame publications and other pool reads append nothing.
            if data.leaves.is_empty() {
                continue;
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
        let start = candidate.leaves.len();
        if group.first.is_some_and(|first| first as usize != start) {
            return Err("logged leaf index differs from the ledger position".into());
        }
        for cm in group.leaves {
            candidate.leaves.push(LeafEntry {
                leaf_index: candidate.leaves.len() as u32,
                note_cm_hex: hex_encode(&cm),
                discovery_v3: None,
            });
        }
        for (cm_out0, pair) in group.pairs {
            let cm = hex_encode(&cm_out0);
            let entry = candidate.leaves[start..]
                .iter_mut()
                .find(|e| e.note_cm_hex == cm)
                .ok_or("published pair has no appended output")?;
            entry.discovery_v3 = Some(pair);
        }
        for nf in group.spent {
            let marker = hex_encode(&nf);
            if candidate.spent_nullifiers_hex.contains(&marker) {
                return Err("replayed nullifier in pool history".into());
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
        let none = |_: &Address, _: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> { Ok(None) };
        let a = || decode(cfg, "fund", 12, &one, &none).unwrap();
        let b = || decode(cfg, "close", 12, &two, &none).unwrap();
        assert!(append(cfg, &st.ledger, &pool, vec![b(), a()]).is_err());
        assert!(decode(cfg, "other", 12, &one, &none).is_err());
        let candidate = append(cfg, &st.ledger, &pool, vec![a(), b()]).unwrap();
        assert_eq!(candidate.leaves.len(), 4);
        assert_eq!(
            candidate.spent_nullifiers_hex,
            [hex_encode(&close.nullifier)]
        );
        assert_eq!(st.ledger.leaves.len(), 1);
        assert!(append(cfg, &candidate, &pool, vec![b()]).is_err());
    }

    /// After the upgrade a JoinSplit's leaves come from its DRGLEAF1 events and its frames from
    /// the relay's publication; both reach the ledger only when the rebuilt root is the pool's.
    #[test]
    fn joinsplit_leaves_and_published_frames_are_rebuilt_from_the_logs() {
        use dreggference_wire::pool5_memo::POOL5_LEAF_EVENT_TAG;
        let (_dir, state) = super::super::tests::test_daemon_state();
        let st = state.lock().unwrap();
        let mut pool = super::super::tests::onchain_pool5_stand_in();
        let cfg = &st.cfg;
        let pair = super::super::tests::fixture_pair(LeafTree::Pool5L1);
        let frames: Vec<Vec<u8>> = pair.memos.iter().map(|m| BASE64.decode(m).unwrap()).collect();
        let memo_hash = hex_decode_fixed::<32>(&pair.memo_hash).unwrap();
        let js = ExecutePool5JoinSplitArgs {
            pool_root: pool.current_root(), nf0: [0x21; 32], nf1: [0x22; 32],
            cm_out0: [0x31; 32], cm_out1: [0x32; 32], pub_asset: [0; 32],
            public_withdraw_amount: 5, relayer_fee: 1, poi_link_commit0: [0; 32],
            poi_link_commit1: [0; 32], memo_hash, decimals: 6,
        };
        pool.insert_leaf(js.cm_out0).unwrap();
        pool.insert_leaf(js.cm_out1).unwrap();
        let relayer = Keypair::new().pubkey().to_string();
        let event = |idx: u32, cm: &[u8; 32]| format!(
            "Program data: {} {} {}",
            BASE64.encode(POOL5_LEAF_EVENT_TAG), BASE64.encode(idx.to_le_bytes()), BASE64.encode(cm),
        );
        let tx = |events: Vec<String>| {
            let mut logs = vec![format!("Program {} invoke [1]", cfg.dreggfi_program_id)];
            logs.extend(events);
            logs.push(format!("Program {} success", cfg.dreggfi_program_id));
            json!({
                "slot": 40, "meta": {"err": null, "logMessages": logs},
                "transaction": {"signatures": ["js"], "message": {
                    "accountKeys": [cfg.dreggfi_program_id, cfg.pool5_pda, relayer],
                    "instructions": [{"programIdIndex": 0, "accounts": [2, 1],
                        "data": bs58::encode(js.encode_bytes()).into_string()}]
                }}
            })
        };
        let logged = tx(vec![event(0, &js.cm_out0), event(1, &js.cm_out1)]);
        let found = |writer: &Address, hash: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> {
            assert_eq!(writer.to_string(), relayer);
            Ok((hash == &memo_hash).then(|| frames.clone()))
        };
        let data = decode(cfg, "js", 40, &logged, &found).unwrap();
        assert_eq!((data.first, data.leaves.clone()), (Some(0), vec![js.cm_out0, js.cm_out1]));
        assert_eq!(data.spent, vec![js.nf0, js.nf1]);
        let candidate = append(cfg, &st.ledger, &pool, vec![data]).unwrap();
        let rebuilt = candidate.leaves[0].discovery_v3.as_ref().unwrap();
        assert_eq!((rebuilt.tx_signature.as_str(), &rebuilt.memos), ("js", &pair.memos));
        assert!(candidate.leaves[1].discovery_v3.is_none());

        // Frames that do not hash to the JoinSplit's memo_hash are refused.
        let other = |_: &Address, _: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> { Ok(Some(vec![frames[1].clone(), frames[0].clone()])) };
        assert!(decode(cfg, "js", 40, &logged, &other).is_err());
        // Logged indices must be contiguous and start where the ledger ends.
        assert!(decode(cfg, "js", 40, &tx(vec![event(0, &js.cm_out0), event(2, &js.cm_out1)]), &found).is_err());
        let late = decode(cfg, "js", 40, &tx(vec![event(1, &js.cm_out0), event(2, &js.cm_out1)]), &found).unwrap();
        assert!(append(cfg, &st.ledger, &pool, vec![late]).is_err());
    }
}
