// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Homogeneous verifier progress only. No wallet operation is batched or re-signed.
use super::*;
use dsig_solana_wire::{
    slab::{STEP_INNER_EQ, STEP_OUTER_EQ, STEP_WPRG_WEIGHTS},
    wire::{
        STAGE_CRANK_STEP, STAGE_ROW_CURSOR, STAGE_STATEMENTS_ROOT, STAGE_STATE_OFF, STAGE_TIER,
        STAGE_VK_DIGEST,
    },
};

pub(super) fn preflight(err: &Value, reason: &str) -> bool {
    if err["code"].as_i64() != Some(-32002) {
        return false;
    }
    match err.pointer("/data/err") {
        Some(Value::String(code)) => code == reason,
        None | Some(Value::Null) => {
            let text = err["message"]
                .as_str()
                .unwrap_or_default()
                .trim_end_matches('.')
                .to_ascii_lowercase();
            match reason {
                "BlockhashNotFound" => matches!(
                    text.as_str(),
                    "transaction simulation failed: blockhash not found" | "blockhash not found"
                ),
                "AlreadyProcessed" => matches!(
                    text.as_str(),
                    "transaction simulation failed: this transaction has already been processed"
                        | "transaction simulation failed: transaction already processed"
                ),
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn retryable(method: &str, err: &Value) -> bool {
    matches!(err["code"].as_i64(), Some(429 | -32429 | -32005 | -32016))
        || (method == "sendTransaction" && preflight(err, "BlockhashNotFound"))
}

fn plan(data: &[u8], rows: usize, words: usize) -> (Option<u16>, usize) {
    if data.len() < STAGE_STATE_OFF || data[STAGE_TIER] != 1 {
        return (None, 1);
    }
    // Only the three measured D12 keys. Never infer a schedule from a label.
    let digest = &data[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT];
    if ![
        Registration::Spend,
        Registration::JoinSplit,
        Registration::Fill,
    ]
    .into_iter()
    .any(|k| digest == k.key().1)
    {
        return (None, 1);
    }
    let at = u32::from_le_bytes(
        data[STAGE_ROW_CURSOR..STAGE_ROW_CURSOR + 4]
            .try_into()
            .unwrap(),
    ) as usize;
    // The first tiled EQ step advances 1128, later steps at most 1248.
    // Using the upper bound here can only shorten the window.
    let (end, stride, size) = match data[STAGE_CRANK_STEP] {
        STEP_WPRG_WEIGHTS => (rows, 260, Some(260)),
        STEP_OUTER_EQ => (rows, 1248, None),
        STEP_INNER_EQ => (words, 1248, None),
        _ => return (None, 1),
    };
    (size, end.saturating_sub(at).div_ceil(stride).clamp(1, 6))
}

fn send_window(url: &str, mut pending: Vec<(String, String)>) -> Result<u64, String> {
    let mut confirmed_slot = 0;
    for attempt in 0..60 {
        if matches!(attempt, 0 | 6 | 18 | 38) {
            for (i, (sig, wire)) in pending.iter().enumerate() {
                if i > 0 {
                    thread::sleep(Duration::from_millis(120));
                }
                // Lost replies and duplicate submissions are reconciled by local signature.
                let response = rpc_raw_call(
                    url,
                    "sendTransaction",
                    json!([wire, {
                        "encoding":"base64","preflightCommitment":"confirmed","maxRetries":2
                    }]),
                );
                match response {
                    Ok(value) if value != *sig => return Err("unexpected crank signature".into()),
                    Err(e) if e.starts_with("preflight rejected:") => return Err(e),
                    _ => {}
                }
            }
        }
        let sigs: Vec<_> = pending.iter().map(|(s, _)| s.as_str()).collect();
        if let Ok(observation) = rpc_raw_call(url, "getSignatureStatuses", json!([sigs])) {
            let entries = observation["value"]
                .as_array()
                .ok_or("missing crank statuses")?;
            if entries.len() != pending.len() {
                return Err("wrong crank status count".into());
            }
            for i in (0..entries.len()).rev() {
                let e = &entries[i];
                if !matches!(
                    e["confirmationStatus"].as_str(),
                    Some("confirmed" | "finalized")
                ) {
                    continue;
                }
                if e.get("err") != Some(&Value::Null) {
                    return Err(format!("crank {} rejected: {}", pending[i].0, e["err"]));
                }
                confirmed_slot =
                    confirmed_slot.max(e["slot"].as_u64().ok_or("missing crank slot")?);
                pending.remove(i);
            }
            if pending.is_empty() {
                return Ok(confirmed_slot);
            }
        }
        thread::sleep(Duration::from_millis(300));
    }
    Err(format!("unresolved crank signature {}", pending[0].0))
}

pub(super) fn advance(
    url: &str,
    verifier: &Address,
    writer: &Keypair,
    vk: &Address,
    stage: &Address,
    view: &VkView<'_>,
    label: &str,
) -> Result<(), String> {
    let serial = std::env::var_os("DREGGFI_SERIAL_CRANKS").is_some();
    let mut sequence = 0;
    let mut slot = 0;
    let mut windows = 0;
    while sequence < 800 {
        let raw = rpc_raw_call(
            url,
            "getAccountInfo",
            json!([stage.to_string(),{
                "encoding":"base64","commitment":"confirmed","minContextSlot":slot,
                "dataSlice":{"offset":0,"length":STAGE_STATE_OFF}
            }]),
        )?;
        let data = BASE64
            .decode(
                raw.pointer("/value/data/0")
                    .and_then(Value::as_str)
                    .ok_or("missing proof stage")?,
            )
            .map_err(|_| "invalid stage data")?;
        if data.len() != STAGE_STATE_OFF || raw["value"]["owner"] != verifier.to_string() {
            return Err("invalid proof stage header".into());
        }
        if zk_stage_verified(&data) {
            eprintln!("[{label}] Stage {stage} VERIFIED after one fused and {sequence} standalone cranks in {windows} windows");
            return Ok(());
        }
        let (chunk, width) = if serial {
            (None, 1)
        } else {
            plan(&data, view.wprg.num_and_rows, view.wprg.num_words)
        };
        let ix = match chunk {
            Some(rows) => {
                dreggference_sdk::pool_tab::ix_zk_verify_crank(verifier, vk, stage, 1, Some(rows))
            }
            None => ix_zk_verify_crank_auto(verifier, vk, stage, &data),
        };
        let hash = get_latest_blockhash(url)?;
        let mut pending = Vec::with_capacity(width);
        for _ in 0..width.min(800 - sequence as usize) {
            let wire = signed_progress_v1(writer, ix.clone(), hash.clone(), sequence)?;
            let tx: VersionedTransaction =
                wincode::deserialize(&wire).map_err(|_| "signed crank encoding")?;
            pending.push((tx.signatures[0].to_string(), BASE64.encode(wire)));
            sequence += 1;
        }
        slot = slot.max(
            send_window(url, pending)
                .map_err(|e| format!("{label} stage {stage} at #{sequence}: {e}"))?,
        );
        windows += 1;
        if windows % 10 == 0 {
            eprintln!("[{label}] cranked {sequence} txs in {windows} windows");
        }
    }
    Err(format!("stage {stage} did not verify within 800 cranks"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blockhash_retry_only_accepts_explicit_preflight_and_node_errors() {
        let mut err = json!({"code":-32002,"message":"Transaction simulation failed: Blockhash not found","data":{"err":"BlockhashNotFound"}});
        assert!(retryable("sendTransaction", &err));
        assert!(!retryable("getTransaction", &err));
        err["data"]["err"] = json!({"InstructionError":[0,{"Custom":429}]});
        assert!(!retryable("sendTransaction", &err));
        err["data"] = Value::Null;
        assert!(retryable("sendTransaction", &err));
        err["message"] = json!("program log: Blockhash not found");
        assert!(!retryable("sendTransaction", &err));
        err["data"] = json!({"err":"AlreadyProcessed"});
        assert!(preflight(&err, "AlreadyProcessed"));
        assert!(!retryable("sendTransaction", &err));
        err["code"] = json!(-32016);
        assert!(retryable("getAccountInfo", &err));
        assert!(!preflight(&err, "AlreadyProcessed"));
    }

    #[test]
    fn bounded_schedule_only_for_registered_everyday_keys() {
        let mut header = [0; STAGE_STATE_OFF];
        header[STAGE_TIER] = 1;
        header[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
        for key in [
            Registration::Spend,
            Registration::Fill,
            Registration::JoinSplit,
        ] {
            header[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&key.key().1);
            assert_eq!(plan(&header, 13074, 13074), (Some(260), 6));
            assert_eq!(plan(&header, 270, 270), (Some(260), 2));
            header[STAGE_TIER] = 2;
            assert_eq!(plan(&header, 13074, 13074), (None, 1));
            header[STAGE_TIER] = 1;
            header[STAGE_VK_DIGEST] ^= 1;
            assert_eq!(plan(&header, 13074, 13074), (None, 1));
        }
    }
}
