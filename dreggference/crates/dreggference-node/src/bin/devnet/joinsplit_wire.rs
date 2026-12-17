//! Binary transport for a JoinSplit and its association evidence. Only
//! the small discovery frames are re-encoded for the journal and sync API.
use base64::{engine::general_purpose::STANDARD, Engine as _};
use serde_json::{json, Value};

pub(super) const MAGIC: &[u8; 8] = b"DRGJSB01";

#[derive(Clone, Copy)]
pub(super) enum Evidence<'a> {
    Independent([&'a [u8]; 2]),
    #[cfg(feature = "pool5-pair-lab")]
    Pair(&'a [u8]),
}

// Both forms use a length-delimited metadata field, raw proof fields and
// two final fixed-size slots. Borrow proof slices from the request buffer.
fn fields<'a, const N: usize>(
    bytes: &'a [u8],
    magic: &[u8],
) -> Result<(Value, [&'a [u8]; N]), String> {
    let header = 8 + N * 4;
    if !(header..=16 * 1024 * 1024).contains(&bytes.len()) || !bytes.starts_with(magic) {
        return Err("invalid JoinSplit frame".into());
    }
    let mut tail = &bytes[header..];
    let mut fields = [&[][..]; N];
    for (i, length) in bytes[8..header].chunks_exact(4).enumerate() {
        let n = u32::from_le_bytes(length.try_into().unwrap()) as usize;
        if n == 0 || n > tail.len() || (i == 0 && n > 65536) || (i >= N - 2 && n != 2136) {
            return Err(format!("invalid JoinSplit frame length at field {i}"));
        }
        (fields[i], tail) = tail.split_at(n);
    }
    if !tail.is_empty() {
        return Err("trailing JoinSplit frame data".into());
    }
    let mut body: Value =
        serde_json::from_slice(fields[0]).map_err(|_| "invalid JoinSplit metadata")?;
    let js = &body["joinsplit"];
    if body.get("drgdisc3_memos").is_some()
        || js.get("proof_bytes").is_some()
        || js["proof_encoding"] != "binary"
    {
        return Err("ambiguous JoinSplit metadata".into());
    }
    body["drgdisc3_memos"] = json!([
        STANDARD.encode(fields[N - 2]),
        STANDARD.encode(fields[N - 1])
    ]);
    Ok((body, fields))
}

pub(super) fn decode(bytes: &[u8]) -> Result<(Value, [&[u8]; 3]), String> {
    let (body, [_, spend, first, second, _, _]) = fields(bytes, MAGIC)?;
    let pair = body["association_proofs"]
        .as_array()
        .filter(|a| a.len() == 2)
        .ok_or("expected two association statements")?;
    if body.get("association_profile").is_some()
        || pair
            .iter()
            .any(|p| p.get("proof_bytes").is_some() || p["proof_encoding"] != "binary")
    {
        return Err("ambiguous JoinSplit metadata".into());
    }
    Ok((body, [spend, first, second]))
}

#[cfg(feature = "pool5-pair-lab")]
pub(super) fn decode_pair(
    bytes: &[u8],
    enabled: bool,
) -> Result<(Value, &[u8], Evidence<'_>), String> {
    use super::joinsplit_pair::{PROFILE_NAME, WIRE};
    if !enabled {
        return Err("paired admission disabled by operator".into());
    }
    let (body, [_, spend, pair, _, _]) = fields(bytes, WIRE.as_bytes())?;
    if body["association_profile"] != PROFILE_NAME
        || body.get("association_proofs").is_some()
        || body["poi_mode"] != "Both"
        || body["settlement_mode"] != "direct_l1"
        || body["input_tree"] != "pool5_l1"
        || body["output_tree"] != "pool5_l1"
        || body["joinsplit"]["depth"] != 12
        || body["joinsplit"]["batch_count"] != 1
    {
        return Err("expected unambiguous D12 direct_l1 paired metadata".into());
    }
    Ok((body, spend, Evidence::Pair(pair)))
}
