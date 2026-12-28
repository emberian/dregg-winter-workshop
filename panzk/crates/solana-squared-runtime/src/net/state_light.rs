// SPDX-License-Identifier: AGPL-3.0-or-later
//! Large GET /state replies. Keep a package inline when it fits, otherwise
//! bind the exact bytes available at the same node's numbered batch route.
//! The transport digest is never a substitute for the light verifier.
use super::RpcResponse;
use crate::core::{Headed, unpacked_walk};
use crate::wire::{BinReader, decode_availability, read_header, read_op_cert};
use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::Value;
use sha2::{Digest, Sha256};

const BASE64: &str = "base64:";
const BATCH: &str = "batch:";
const HEX_LIMIT: usize = 2 * 1024 * 1024;
// Leave room for the rest of the state when base64 expands by 4/3.
const INLINE: usize = 1500 * 1024;

fn seq(state: &Value) -> Result<u64, String> {
    state["batches"].as_str().and_then(|s| s.parse::<u64>().ok())
        .and_then(|n| n.checked_sub(1)).ok_or_else(|| "no batch for this state".into())
}

/// RPC and cursor reads retain their hex format, including the full
/// snapshot requested with three zero cursors.
pub(super) fn compact(mut response: RpcResponse) -> RpcResponse {
    if let RpcResponse::Ok(state) = &mut response
        && let Some(light) = state["light"].as_str()
        && light.len() >= HEX_LIMIT
    {
        let Ok(bytes) = hex::decode(light) else {
            return RpcResponse::Err("invalid light package hex".into());
        };
        let tag = if bytes.len() <= INLINE {
            format!("{BASE64}{}", STANDARD.encode(bytes))
        } else {
            let Ok(n) = seq(state) else {
                return RpcResponse::Err("no batch for this state".into());
            };
            format!("{BATCH}{n}:{:x}", Sha256::digest(bytes))
        };
        state["light"] = Value::String(tag);
    }
    response
}

fn unhex(value: &Value) -> Result<Vec<u8>, String> {
    hex::decode(value.as_str().ok_or("expected hex")?).map_err(|e| e.to_string())
}

// write_availability writes one word count, a 50-byte commitment, a u32
// length and at most 16 MiB of sample bytes (solana-squared-wire).
const MAX_AVAILABILITY: usize = 55 + (16 << 20);

/// Serve just the evidence for a numbered batch. Keep the wire framing
/// intact so legacy and projected replies use the same package writer.
pub(super) fn project(response: RpcResponse) -> RpcResponse {
    let mut fields = match response {
        RpcResponse::Ok(Value::Object(fields)) => fields,
        RpcResponse::Ok(_) => return RpcResponse::Err("missing batch".into()),
        other => return other,
    };
    let Some(encoded) = fields.remove("availability_hex") else {
        return RpcResponse::Err("missing batch sample".into());
    };
    let Ok(bytes) = unhex(&encoded) else {
        return RpcResponse::Err("invalid batch sample".into());
    };
    if bytes.len() > MAX_AVAILABILITY {
        return RpcResponse::Err("oversize batch sample".into());
    }
    fields.retain(|k, _| matches!(k.as_str(), "seq" | "header_hex" | "cert_hex" | "handoffs_hex"));
    fields.insert("availability_base64".into(), Value::String(STANDARD.encode(bytes)));
    RpcResponse::Ok(Value::Object(fields))
}

fn sample(batch: &Value) -> Result<Vec<u8>, String> {
    let Some(encoded) = batch.get("availability_base64") else {
        // Older servers ignore the optional query and send a full batch.
        return unhex(&batch["availability_hex"]);
    };
    let text = encoded.as_str().ok_or("invalid batch sample")?;
    if batch.get("availability_hex").is_some() || text.len() > MAX_AVAILABILITY.div_ceil(3) * 4 {
        return Err("ambiguous or oversize batch sample".into());
    }
    let bytes = STANDARD.decode(text).map_err(|e| e.to_string())?;
    if bytes.len() > MAX_AVAILABILITY { return Err("oversize batch sample".into()); }
    Ok(bytes)
}

/// Reuse the node's package writer for the batch returned by /light/batch.
fn package(batch: &Value, n: u64) -> Result<Vec<u8>, String> {
    let header = read_header(&unhex(&batch["header_hex"])?)?;
    if batch["seq"] != n.to_string() || header.seq != n {
        return Err("wrong light batch".into());
    }
    let raw = unhex(&batch["cert_hex"])?;
    let mut r = BinReader::new(&raw);
    let cert = read_op_cert(&mut r).filter(|_| r.is_empty()).ok_or("invalid batch certificate")?;
    let walk = unpacked_walk(&unhex(&batch["handoffs_hex"])?).ok_or("invalid batch walk")?;
    let availability = decode_availability(&sample(batch)?).ok_or("invalid batch sample")?;
    Headed { walk: &walk, header: &header, cert: &cert, availability: &availability }.package()
}

/// Restore the exact verifier input. Only fetch a locally constructed path
/// at the state gateway, never a URL provided by the response.
pub fn decode(state: &Value, get: impl FnOnce(&str) -> Result<Value, String>) -> Result<Vec<u8>, String> {
    let text = state["light"].as_str().ok_or("expected a light package string")?;
    if let Some(body) = text.strip_prefix(BASE64) {
        if body.is_empty() || body.len() > INLINE.div_ceil(3) * 4 {
            return Err("invalid base64 light package length".into());
        }
        return STANDARD.decode(body).map_err(|e| e.to_string());
    }
    let Some(reference) = text.strip_prefix(BATCH) else { return unhex(&state["light"]) };
    let n = seq(state)?;
    let digest = reference.strip_prefix(&format!("{n}:")).ok_or("wrong light batch number")?;
    if digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
        return Err("invalid light package digest".into());
    }
    let bytes = package(&get(&format!("/light/batch/{n}?package=1"))?, n)?;
    if format!("{:x}", Sha256::digest(&bytes)) != digest {
        return Err("batch differs from the state light package".into());
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn preserves_the_whole_package_and_other_fields() {
        for len in [0, HEX_LIMIT / 2 - 1, HEX_LIMIT / 2, HEX_LIMIT / 2 + 1, 1_158_480, INLINE] {
            let bytes: Vec<_> = (0..len).map(|i| i as u8).collect();
            let legacy = hex::encode(&bytes);
            let state = json!({ "light": legacy, "batches": "1", "of": null });
            let RpcResponse::Ok(mut reply) = compact(RpcResponse::Ok(state.clone())) else {
                panic!("failed to encode a valid package");
            };
            assert!(decode(&reply, |_| panic!("inline read")).unwrap() == bytes);
            if legacy.len() < HEX_LIMIT {
                assert_eq!(reply, state);
            } else {
                assert!(reply["light"].as_str().unwrap().starts_with(BASE64));
                assert!(serde_json::to_vec(&reply).unwrap().len() < 2 * 1024 * 1024);
                reply["light"] = Value::String(legacy);
                assert_eq!(reply, state);
            }
        }
    }

    #[test]
    fn pin_is_of_the_original_bytes_and_only_the_local_batch_is_requested() {
        let bytes = vec![42; INLINE + 1];
        let state = json!({ "light": hex::encode(&bytes), "batches": "14" });
        let RpcResponse::Ok(mut reply) = compact(RpcResponse::Ok(state)) else { panic!() };
        assert_eq!(reply["light"], format!("batch:13:{:x}", Sha256::digest(bytes)));
        let mut fetched = false;
        assert!(decode(&reply, |path| {
            fetched = true;
            assert_eq!(path, "/light/batch/13?package=1");
            Ok(Value::Null)
        }).is_err());
        assert!(fetched);
        reply["batches"] = json!("15");
        assert!(decode(&reply, |_| panic!("wrong batch")).is_err());
    }

    #[test]
    fn projection_keeps_just_the_verifier_inputs_and_preserves_errors() {
        let full = json!({"seq":"3","header_hex":"aa","cert_hex":"bb","handoffs_hex":"00",
            "availability_hex":"00ff","data_hex":"ac","accounts":[{}],"exits":[{}],"settled":true});
        let RpcResponse::Ok(projected) = project(RpcResponse::Ok(full.clone())) else { panic!() };
        assert_eq!(projected, json!({"seq":"3","header_hex":"aa","cert_hex":"bb","handoffs_hex":"00",
            "availability_base64":"AP8="}));
        assert_eq!(sample(&full).unwrap(), sample(&projected).unwrap());
        for invalid in [json!({"availability_base64":"AP9="}), json!({"availability_base64":null}),
            json!({"availability_base64":"AP8=","availability_hex":"00ff"})] {
            assert!(sample(&invalid).is_err());
        }
        assert!(matches!(project(RpcResponse::Err("absent".into())), RpcResponse::Err(s) if s == "absent"));
        assert!(matches!(project(RpcResponse::Ok(json!({}))), RpcResponse::Err(_)));
    }

    #[test]
    fn rejects_malformed_encodings_before_fetch() {
        let read = |text| decode(&json!({ "light": text, "batches": "1" }), |_| panic!("unexpected fetch"));
        assert_eq!(read("00ff").unwrap(), [0, 255]);
        assert_eq!(read("base64:AP8=").unwrap(), [0, 255]);
        for bad in ["0", "AP8=", "batch:0:bad", "batch:https://elsewhere/", "b64:AP8=", "base64:",
                    "base64:AP8", "base64:AP9=", "base64:AP8==", "base64:AP8=\n", "base64:_w=="] {
            assert!(read(bad).is_err(), "accepted {bad:?}");
        }
        assert!(decode(&Value::Null, |_| panic!()).is_err());
    }
}
