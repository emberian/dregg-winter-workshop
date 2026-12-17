//! Binary transport for a JoinSplit and its association batch (`DRGJSB02`: metadata, the
//! JoinSplit proof, the association batch proof for opcode 121, two discovery frames). Only the
//! small discovery frames are re-encoded for the journal and sync API.
use base64::{engine::general_purpose::STANDARD, Engine as _};
use serde_json::{json, Value};

pub(super) const MAGIC: &[u8; 8] = b"DRGJSB02";

#[derive(Clone, Copy)]
pub(super) enum Evidence<'a> {
    /// The association batch proof opcode 121 checks.
    Batch(&'a [u8]),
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

pub(super) fn decode(bytes: &[u8]) -> Result<(Value, [&[u8]; 2]), String> {
    let (body, [_, spend, association, _, _]) = fields(bytes, MAGIC)?;
    let header = &body["association"];
    if body.get("association_profile").is_some()
        || body.get("association_proofs").is_some()
        || !header.is_object()
        || header.get("proof_bytes").is_some()
        || header["proof_encoding"] != "binary"
    {
        return Err("ambiguous JoinSplit metadata".into());
    }
    Ok((body, [spend, association]))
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
        || body.get("association").is_some()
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

#[cfg(test)]
mod tests {
    use super::*;

    fn frame() -> Vec<u8> {
        let meta = serde_json::to_vec(&json!({
            "joinsplit": {"proof_encoding": "binary"},
            "association": {"proof_encoding": "binary"},
        }))
        .unwrap();
        let fields = [meta, vec![1; 40], vec![2; 30], vec![4; 2136], vec![5; 2136]];
        let mut out = MAGIC.to_vec();
        for f in &fields {
            out.extend_from_slice(&(f.len() as u32).to_le_bytes());
        }
        for f in &fields {
            out.extend_from_slice(f);
        }
        out
    }

    /// The binary request decodes only with every declared length exact:
    /// truncation anywhere, a trailing byte, or a zero or oversized length
    /// field is refused before any proof is parsed.
    #[test]
    fn frame_decodes_only_exact_lengths() {
        let frame = frame();
        let (body, [spend, association]) = decode(&frame).unwrap();
        assert_eq!((spend.len(), association.len()), (40, 30));
        assert_eq!(body["drgdisc3_memos"].as_array().unwrap().len(), 2);
        for at in [0, 7, 8, 31, 32, frame.len() - 1] {
            assert!(decode(&frame[..at]).is_err(), "truncated at {at}");
        }
        assert!(decode(&[&frame[..], &[0]].concat()).is_err());
        for start in (8..28).step_by(4) {
            for n in [0u32, u32::MAX] {
                let mut bad = frame.clone();
                bad[start..start + 4].copy_from_slice(&n.to_le_bytes());
                assert!(decode(&bad).is_err(), "length field at {start} = {n}");
            }
        }
    }
}
