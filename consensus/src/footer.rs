//! Conditional opening of a valid Agave 4.5.0 Alpenglow block.
//!
//! The receiver authenticates the network, slot, shred version and BlockId.
//! This verifies compact paths to a separately certified block, not consensus,
//! signatures or execution. It assumes one FEC set each for the footer and
//! final tick, with their contents entirely in their first data shreds.
//! Agave truncates children to 20 bytes at both levels of the tree.

use serde_json::Value;
use sha2::{Digest, Sha256};

type Hash = [u8; 32];
type Check<T> = Result<T, String>;

// Largest data-shred budget across Agave 4.5.0 slot-time regimes.
const MAX_FEC_SETS: usize = 32_768 / 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Opening {
    pub bank: Hash,
    pub last: Hash,
    pub parent_slot: u64,
    pub parent: Hash,
    /// Root of the last FEC set, for checking a successor's chained root.
    pub tick_root: Hash,
    /// Raw footer freeze time. The execution clock may be earlier.
    pub producer_ns: u64,
}

fn fixed<const N: usize>(v: &Value) -> Check<[u8; N]> {
    let mut out = [0; N];
    hex::decode_to_slice(v.as_str().ok_or("expected hex string")?, &mut out)
        .map_err(|_| format!("expected {N} hex-encoded bytes"))?;
    Ok(out)
}

fn pair(left: &[u8], right: &[u8]) -> Hash {
    Sha256::new()
        .chain_update(b"\x01SOLANA_MERKLE_SHREDS_NODE")
        .chain_update(&left[..20])
        .chain_update(&right[..20])
        .finalize()
        .into()
}

/// Rebuild one 32+32 FEC root. A path alone grants no authority.
pub fn packet_root(
    slot: u64,
    version: u16,
    index: u32,
    wire: &Value,
    completion: Option<u8>,
) -> Check<(Hash, Vec<u8>)> {
    let [header, body, path] = wire.as_array().ok_or("expected packet")?.as_slice() else {
        return Err("expected header, body and path".into());
    };
    let header = fixed::<24>(header)?;
    if header[1..9] != slot.to_le_bytes()
        || header[9..13] != index.to_le_bytes()
        || header[13..15] != version.to_le_bytes()
        || header[15..19] != (index & !31).to_le_bytes()
    {
        return Err("shred identity".into());
    }
    let capacity = match header[0] {
        0x96 => 963,
        0xb6 => 899,
        _ => return Err("data variant".into()),
    };
    let offset = u16::from_le_bytes([header[19], header[20]]);
    if offset == 0 || u64::from(offset) > slot {
        return Err("parent distance".into());
    }
    if completion.is_some_and(|flags| flags != header[21] & 0xc0) {
        return Err("component boundary".into());
    }
    // The omitted 64-byte leader signature is included in the declared size.
    let size = usize::from(u16::from_le_bytes([header[22], header[23]]));
    let body = body.as_str().ok_or("expected shred body")?;
    if !(88..=88 + capacity).contains(&size) || body.len() != (size - 88) * 2 {
        return Err("shred size".into());
    }
    let body = hex::decode(body).map_err(|_| "invalid shred body")?;
    let tail = fixed::<152>(path)?;
    // Signatures lie outside the leaf. Restore only the zero padding.
    let mut node: Hash = Sha256::new()
        .chain_update(b"\x00SOLANA_MERKLE_SHREDS_LEAF")
        .chain_update(header)
        .chain_update(&body)
        .chain_update(&[0u8; 963][..capacity - body.len()])
        .chain_update(&tail[..32])
        .finalize()
        .into();
    let mut position = index % 32;
    for sibling in tail[32..].as_chunks::<20>().0 {
        node = if position & 1 == 0 {
            pair(&node, sibling)
        } else {
            pair(sibling, &node)
        };
        position >>= 1;
    }
    Ok((node, body))
}

/// Verify the five compact shred paths and the upper BlockId tree.
/// The effective parent is committed by the upper link, which can account
/// for an UpdateParent earlier in a valid block.
pub fn open(slot: u64, version: u16, block: Hash, witness: &Value) -> Check<Opening> {
    let prefix = witness["prefix"].as_array().ok_or("expected FEC prefix")?;
    if prefix.len() > MAX_FEC_SETS - 3 {
        return Err("too many FEC sets".into());
    }
    let count = prefix.len() as u32 + 3;
    let start = (count - 2) * 32;
    let [before, first, end, tick, last] = witness["shreds"]
        .as_array()
        .ok_or("expected shreds")?
        .as_slice()
    else {
        return Err("expected five shreds".into());
    };
    let (prev, _) = packet_root(slot, version, start - 1, before, Some(0x40))?;
    let (marker_root, marker) = packet_root(slot, version, start, first, Some(0))?;
    let (end_root, _) = packet_root(slot, version, start + 31, end, Some(0x40))?;
    let (tick_root, entry) = packet_root(slot, version, start + 32, tick, Some(0))?;
    let (last_root, _) = packet_root(slot, version, start + 63, last, Some(0xc0))?;
    if marker_root != end_root || tick_root != last_root {
        return Err("FEC disagreement".into());
    }
    let [parent_slot, parent] = witness["parent"]
        .as_array()
        .ok_or("expected parent")?
        .as_slice()
    else {
        return Err("expected parent slot and id".into());
    };
    let parent_slot = parent_slot
        .as_u64()
        .filter(|s| *s < slot)
        .ok_or("parent slot")?;
    let parent = fixed::<32>(parent)?;
    let link = Sha256::new()
        .chain_update(parent_slot.to_le_bytes())
        .chain_update(parent)
        .chain_update(count.to_le_bytes())
        .finalize()
        .into();
    let mut roots = Vec::<Hash>::with_capacity(count as usize + 1);
    for item in prefix {
        let mut root = [0; 32];
        root[..20].copy_from_slice(&fixed::<20>(item)?);
        roots.push(root);
    }
    roots.extend([prev, marker_root, tick_root, link]);
    while roots.len() > 1 {
        let n = roots.len();
        for i in (0..n).step_by(2) {
            roots[i / 2] = pair(&roots[i], &roots[(i + 1).min(n - 1)]);
        }
        roots.truncate(n.div_ceil(2));
    }
    if roots[0] != block {
        return Err("block ID".into());
    }
    fields(parent_slot, parent, tick_root, &marker, &entry)
}

fn fields(
    parent_slot: u64,
    parent: Hash,
    tick_root: Hash,
    marker: &[u8],
    entry: &[u8],
) -> Check<Opening> {
    if marker.len() < 58
        || marker[..11] != [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
        || usize::from(u16::from_le_bytes([marker[11], marker[12]])) != marker.len() - 13
        || marker[13] != 1
    {
        return Err("V1 footer".into());
    }
    if entry.len() != 56
        || entry[..8] != 1u64.to_le_bytes()
        || entry[8..16] != 1u64.to_le_bytes()
        || entry[48..] != [0; 8]
    {
        return Err("final tick".into());
    }
    Ok(Opening {
        bank: marker[14..46].try_into().unwrap(),
        last: entry[16..48].try_into().unwrap(),
        producer_ns: u64::from_le_bytes(marker[46..54].try_into().unwrap()),
        parent_slot,
        parent,
        tick_root,
    })
}

/// Return the bank hash, last blockhash and effective parent BlockId.
pub fn extract(slot: u64, version: u16, block: Hash, witness: &Value) -> Check<(Hash, Hash, Hash)> {
    let x = open(slot, version, block, witness)?;
    Ok((x.bank, x.last, x.parent))
}

/// Project a complete, ordered vector of 1203-byte data shreds into the
/// compact witness. This producer supports a first-shred V1 header and
/// assumes the header parent remains effective. It does not validate the
/// rest of the block. Always open against an independently accepted ID.
pub fn compact(slot: u64, version: u16, shreds: &[Vec<u8>]) -> Check<Value> {
    let n = shreds.len();
    if !(96..=MAX_FEC_SETS * 32).contains(&n)
        || !n.is_multiple_of(32)
        || shreds.iter().any(|s| s.len() != 1203)
    {
        return Err("expected complete 32-shred data sets".into());
    }
    let wire = |i: usize| -> Check<Value> {
        let raw = &shreds[i];
        let size = usize::from(u16::from_le_bytes([raw[86], raw[87]]));
        let stop = match raw[64] {
            0x96 => 1203,
            0xb6 => 1139,
            _ => return Err("data variant".into()),
        };
        let tail = stop - 152;
        if !(88..=tail).contains(&size) || raw[size..tail].iter().any(|&b| b != 0) {
            return Err("shred size or padding".into());
        }
        Ok(serde_json::json!([
            hex::encode(&raw[64..88]),
            hex::encode(&raw[88..size]),
            hex::encode(&raw[tail..stop])
        ]))
    };
    let (_, header) = packet_root(slot, version, 0, &wire(0)?, None)?;
    if header.len() != 54 || header[..14] != [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 41, 0, 1] {
        return Err("expected V1 block header".into());
    }
    let parent_slot = u64::from_le_bytes(header[14..22].try_into().unwrap());
    let mut prefix = Vec::with_capacity(n / 32 - 3);
    for i in (0..n - 96).step_by(32) {
        let (root, _) = packet_root(slot, version, i as u32, &wire(i)?, None)?;
        prefix.push(hex::encode(&root[..20]));
    }
    let suffix = [
        wire(n - 65)?,
        wire(n - 64)?,
        wire(n - 33)?,
        wire(n - 32)?,
        wire(n - 1)?,
    ];
    Ok(serde_json::json!({
        "parent":[parent_slot,hex::encode(&header[22..])],
        "prefix":prefix,
        "shreds":suffix
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::read::GzDecoder;
    use serde_json::json;
    use std::io::Read;

    const MAIN_SLOT: u64 = 473_100_911;
    const MAIN_VERSION: u16 = 50093;
    const RUN_VERSION: u16 = 64091;

    fn word(s: &str) -> Hash {
        fixed(&json!(s)).unwrap()
    }

    fn mainnet() -> (Hash, Value) {
        (
            word("3edf18b21d8b10d336483fd39b8150434fb8b4e1a3b16e1530eb1fb85951f0f1"),
            serde_json::from_str(include_str!("../research/bank/footer-473100911.json")).unwrap(),
        )
    }

    #[test]
    fn archived_mainnet_footer() {
        let (id, w) = mainnet();
        assert_eq!(
            extract(MAIN_SLOT, MAIN_VERSION, id, &w).unwrap(),
            (
                word("5a4ca2b36876faa97b904e3700da49a625feff293d056051f94a5a2849416620"),
                word("c83dac56273f596b4a26ac98af04ed375d835f169615f77e7b308ae3b977815b"),
                word("933d60c9661067557cd120688608f8f6c42735917099e9889276cbcde57718af"),
            )
        );
    }

    fn inflate(data: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        GzDecoder::new(data).read_to_end(&mut out).unwrap();
        out
    }

    #[test]
    fn run10_links_and_raw_shred_equivalence() {
        // The subject here is the footer relation. These expected block
        // IDs are fixture data, not a source of finality.
        let packets: Vec<Value> = serde_json::from_slice(&inflate(include_bytes!(
            "../../panzk/research/public_agent/fixtures/run10-headers.json.gz"
        )))
        .unwrap();
        assert_eq!(packets.len(), 11);
        let mut previous = word("1151fe1f1768bc86d05f34c83ca6e331f3170f24385ba48afd416500668eee16");
        for (slot, packet) in (3u64..=13).zip(packets) {
            assert_eq!(packet["slot"], slot);
            let block = fixed(&packet["block"]).unwrap();
            let opening = open(slot, RUN_VERSION, block, &packet["footer"]).unwrap();
            assert_eq!((opening.parent_slot, opening.parent), (slot - 1, previous));
            previous = block;
            if slot == 10 {
                assert_eq!(
                    opening.bank,
                    word("c6cefd2485e4f406e025f4c780e6adebf626212a4d71633ca84bd26a1065a29e")
                );
                assert_eq!(
                    opening.last,
                    word("db6c0fb047803ea68a2b39e8d2e1139d4fbf38e54f7cae151eba052600645604")
                );
                assert_eq!(
                    opening.tick_root,
                    word("93f4d263f3f89de9e5e59a099fe43f61278db22d2f7d760ddc3d937d68a8ee4a")
                );
                assert_eq!(opening.producer_ns / 1_000_000_000, 1797380936);
            }
            if slot >= 10 {
                let packed: [&[u8]; 4] = [
                    include_bytes!("../research/lean-client/capture/10.gz"),
                    include_bytes!("../research/lean-client/capture/11.gz"),
                    include_bytes!("../research/lean-client/capture/12.gz"),
                    include_bytes!("../research/lean-client/capture/13.gz"),
                ];
                let mut shreds: Vec<_> = inflate(packed[(slot - 10) as usize])
                    .as_chunks::<1203>()
                    .0
                    .iter()
                    .map(|s| s.to_vec())
                    .collect();
                assert_eq!(
                    compact(slot, RUN_VERSION, &shreds).unwrap(),
                    packet["footer"]
                );
                shreds[0][142] = 1;
                assert!(compact(slot, RUN_VERSION, &shreds).is_err());
                shreds.pop();
                assert!(compact(slot, RUN_VERSION, &shreds).is_err());
            }
        }
    }

    #[test]
    fn binds_domain_positions_and_paths() {
        let (mut id, w) = mainnet();
        assert!(open(MAIN_SLOT + 1, MAIN_VERSION, id, &w).is_err());
        assert!(open(MAIN_SLOT, MAIN_VERSION + 1, id, &w).is_err());
        id[31] ^= 1;
        assert!(open(MAIN_SLOT, MAIN_VERSION, id, &w).is_err());
        id[31] ^= 1;
        let rejects = |bad: &Value| assert!(open(MAIN_SLOT, MAIN_VERSION, id, bad).is_err());
        for part in [
            "/prefix/0",
            "/parent/1",
            "/shreds/0/2",
            "/shreds/1/1",
            "/shreds/2/0",
            "/shreds/3/1",
            "/shreds/4/2",
        ] {
            let mut altered = w.clone();
            let field = altered.pointer_mut(part).unwrap();
            let mut bytes = hex::decode(field.as_str().unwrap()).unwrap();
            bytes[0] ^= 1;
            *field = json!(hex::encode(bytes));
            rejects(&altered);
        }
        for part in [
            "/prefix/1",
            "/parent/1",
            "/shreds/0/0",
            "/shreds/1/1",
            "/shreds/2/2",
        ] {
            let mut short = w.clone();
            *short.pointer_mut(part).unwrap() = json!("ff");
            rejects(&short);
        }
        let mut bad = w.clone();
        bad["parent"][0] = json!(MAIN_SLOT - 2);
        rejects(&bad);
        let mut bad = w.clone();
        bad["shreds"].as_array_mut().unwrap().swap(1, 3);
        rejects(&bad);
        let mut bad = w.clone();
        bad["prefix"] = json!(vec!["00".repeat(20); MAX_FEC_SETS]);
        rejects(&bad);
        let mut bad = w;
        bad["shreds"].as_array_mut().unwrap().pop();
        rejects(&bad);
    }

    #[test]
    fn checks_component_grammar_even_with_matched_hashes() {
        let (_, w) = mainnet();
        let body = |i: usize| hex::decode(w["shreds"][i][1].as_str().unwrap()).unwrap();
        let marker = body(1);
        let tick = body(3);
        let parse = |a: &[u8], b: &[u8]| fields(1, [0; 32], [0; 32], a, b);
        assert!(parse(&marker, &tick).is_ok());
        for offset in [0, 8, 10, 11, 12, 13] {
            let mut wrong = marker.clone();
            wrong[offset] ^= 1;
            assert!(parse(&wrong, &tick).is_err());
        }
        for offset in [0, 8, 48, 55] {
            let mut wrong = tick.clone();
            wrong[offset] ^= 1;
            assert!(parse(&marker, &wrong).is_err());
        }
        assert!(parse(&marker[..13], &tick).is_err());
        assert!(parse(&marker, &tick[..55]).is_err());
    }
}
