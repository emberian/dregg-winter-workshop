//! Extract a V1 fast certificate from a successor's opened footer.
//! Callers must still verify its votes under an independently pinned table.
use serde_json::Value;
use std::error::Error;

pub fn fast(
    slot: u64,
    block: [u8; 32],
    carrier_footer: &Value,
) -> Result<(String, String), Box<dyn Error>> {
    let body = carrier_footer["shreds"][1][1]
        .as_str()
        .filter(|s| s.len() <= 2 * 963)
        .ok_or("missing carrier marker")?;
    let marker = hex::decode(body)?;
    if marker.len() < 58
        || marker[..11] != [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
        || usize::from(u16::from_le_bytes([marker[11], marker[12]])) != marker.len() - 13
        || marker[13] != 1
    {
        return Err("expected V1 footer".into());
    }
    let (_, aggregate) = marker
        .get(55 + usize::from(marker[54])..)
        .and_then(|c| c.split_first())
        .filter(|(tag, _)| **tag == 1)
        .ok_or("missing successor certificate")?;
    if aggregate.len() < 138 || aggregate[..8] != slot.to_le_bytes() || aggregate[8..40] != block {
        return Err("wrong certificate target".into());
    }
    let end = 138 + usize::from(u16::from_le_bytes([aggregate[136], aggregate[137]]));
    // Fast path: no second notarization aggregate. Remaining reward
    // certificates, if present, are outside the finality decision.
    if aggregate.get(end) != Some(&0) {
        return Err("truncated or non-fast certificate".into());
    }
    Ok((
        hex::encode(&aggregate[40..136]),
        hex::encode(&aggregate[138..end]),
    ))
}
