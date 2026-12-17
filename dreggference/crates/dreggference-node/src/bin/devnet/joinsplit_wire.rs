//! Binary transport for the same JoinSplit and two independent PoI proofs.
//! Only the small discovery frames are re-encoded for the journal and sync API.
use base64::{engine::general_purpose::STANDARD, Engine as _};
use serde_json::{json, Value};

pub(super) const MAGIC: &[u8; 8] = b"DRGJSB01";
const HEADER: usize = 8 + 6 * 4;

pub(super) fn decode(bytes: &[u8]) -> Result<(Value, [&[u8]; 3]), String> {
    if !(HEADER..=16 * 1024 * 1024).contains(&bytes.len()) || !bytes.starts_with(MAGIC) {
        return Err("invalid JoinSplit frame".into());
    }
    let mut tail = &bytes[HEADER..];
    let mut fields = [&[][..]; 6];
    for (i, length) in bytes[8..HEADER].chunks_exact(4).enumerate() {
        let n = u32::from_le_bytes(length.try_into().unwrap()) as usize;
        if n == 0 || n > tail.len() || (i == 0 && n > 65536) || (i >= 4 && n != 2136) {
            return Err(format!("invalid JoinSplit frame length at field {i}"));
        }
        (fields[i], tail) = tail.split_at(n);
    }
    if !tail.is_empty() {
        return Err("trailing JoinSplit frame data".into());
    }
    let [meta, spend, first, second, left, right] = fields;
    let mut body: Value = serde_json::from_slice(meta).map_err(|_| "invalid JoinSplit metadata")?;
    let pair = body["association_proofs"]
        .as_array()
        .filter(|a| a.len() == 2)
        .ok_or("expected two association statements")?;
    if body.get("drgdisc3_memos").is_some()
        || [&body["joinsplit"], &pair[0], &pair[1]]
            .iter()
            .any(|p| p.get("proof_bytes").is_some() || p["proof_encoding"] != "binary")
    {
        return Err("ambiguous JoinSplit metadata".into());
    }
    body["drgdisc3_memos"] = json!([STANDARD.encode(left), STANDARD.encode(right)]);
    Ok((body, [spend, first, second]))
}
