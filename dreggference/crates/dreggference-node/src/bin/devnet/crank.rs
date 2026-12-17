// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Homogeneous verifier progress only. No wallet operation is batched or re-signed.
use super::*;
use dsig_solana_wire::{
    meter::METER,
    slab::{STEP_INNER_EQ, STEP_OUTER_EQ, STEP_WPRG_WEIGHTS},
    wire::{
        STAGE_CRANK_STEP, STAGE_ROW_CURSOR, STAGE_STATE_OFF,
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

/// What the verifier's meter charges for one weight row of `view`, on average over its rows.
fn weight_row_price(view: &VkView<'_>) -> u64 {
    let rows = view.wprg.num_and_rows;
    let terms: usize = (0..rows)
        .flat_map(|i| (0..3).map(move |side| (i, side)))
        .map(|(i, side)| {
            let (lo, hi) = view.wprg.row_term_range(i, side);
            hi - lo
        })
        .sum();
    METER.weight_row + METER.weight_term * terms as u64 / rows.max(1) as u64
}

/// How many identical counted cranks to send in one window: the cranks the current row phase
/// still needs at the meter's prices and budget (`meter::METER`), at least one and at most six.
/// A crank that finds its phase finished works on the next one, and one that finds the stage
/// verified returns at once.
fn window_width(data: &[u8], rows: usize, words: usize, row_price: u64) -> usize {
    if data.len() < STAGE_STATE_OFF {
        return 1;
    }
    let at = u32::from_le_bytes(
        data[STAGE_ROW_CURSOR..STAGE_ROW_CURSOR + 4]
            .try_into()
            .unwrap(),
    ) as usize;
    let (end, price) = match data[STAGE_CRANK_STEP] {
        STEP_WPRG_WEIGHTS => (rows, row_price),
        STEP_OUTER_EQ => (rows, METER.eq_parent),
        STEP_INNER_EQ => (words, METER.eq_parent),
        _ => return 1,
    };
    (end.saturating_sub(at) as u64 * price).div_ceil(METER.budget).clamp(1, 6) as usize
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
    let row_price = weight_row_price(view);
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
        let width = if serial {
            1
        } else {
            window_width(&data, view.wprg.num_and_rows, view.wprg.num_words, row_price)
        };
        let ix = ix_zk_verify_crank_auto(verifier, vk, stage);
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
    fn window_width_follows_the_work_left_in_a_row_phase() {
        let mut header = [0; STAGE_STATE_OFF];
        header[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
        let row = METER.budget / 300;
        assert_eq!(window_width(&header, 13_081, 12_992, row), 6);
        assert_eq!(window_width(&header, 270, 270, row), 1);
        header[STAGE_ROW_CURSOR..STAGE_ROW_CURSOR + 4].copy_from_slice(&12_500u32.to_le_bytes());
        assert_eq!(window_width(&header, 13_081, 12_992, row), 2);
        header[STAGE_CRANK_STEP] = STEP_INNER_EQ;
        let words = 12_500 + (2 * METER.budget / METER.eq_parent) as usize;
        assert_eq!(window_width(&header, 13_081, words, row), 2);
        header[STAGE_CRANK_STEP] = 9;
        assert_eq!(window_width(&header, 13_081, 12_992, row), 1);
    }
}
