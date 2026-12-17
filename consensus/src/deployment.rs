//! Transport for the Run10 credit and paired expiry banks. Restoring account
//! images authenticates neither bank. Apply bank::observe_credits or bank::recover.
use crate::{bank, delta::hex_decode};
use flate2::{read::MultiGzDecoder, write::GzEncoder, Compression};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::io::Read;

type Check<T> = Result<T, String>;
const GROUPS: [&str; 2] = ["credit", "expire"];
const CAP: usize = 8 << 20;

pub fn decode(data: &[u8]) -> Check<Value> {
    if data.len() > CAP {
        return Err("packet size".into());
    }
    let mut raw = Vec::new();
    MultiGzDecoder::new(data)
        .take(CAP as u64 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| e.to_string())?;
    if raw.len() > CAP {
        return Err("gzip size".into());
    }
    serde_json::from_slice(&raw).map_err(|e| e.to_string())
}

pub fn encode(doc: &Value) -> Check<Vec<u8>> {
    let mut writer = GzEncoder::new(Vec::new(), Compression::best());
    serde_json::to_writer(&mut writer, doc).map_err(|e| e.to_string())?;
    writer.finish().map_err(|e| e.to_string())
}

fn references(doc: &Value) -> Check<String> {
    let object = doc.as_object().ok_or("envelope")?;
    if object.len() != 3
        || !["credit", "expire", "blobs"]
            .iter()
            .all(|k| object.contains_key(*k))
    {
        return Err("envelope".into());
    }
    let code_key = hex::encode(bank::program_data()?);
    let mut code = BTreeSet::new();
    let mut used = BTreeSet::new();
    for name in GROUPS {
        let rows = doc[name]["changes"].as_array().ok_or("changes")?;
        if rows.len() > 64 {
            return Err("row limit".into());
        }
        if rows.iter().filter(|row| row["key"] == code_key).count() != 1 {
            return Err("missing code row".into());
        }
        for row in rows {
            for side in ["old", "new"] {
                let image = row.get(side).ok_or("missing side")?;
                if image.is_null() {
                    if row["key"] == code_key {
                        return Err("missing code side".into());
                    }
                    continue;
                }
                let obj = image.as_object().ok_or("image")?;
                if obj.len() != 4
                    || !["lamports", "owner", "executable", "data_ref"]
                        .iter()
                        .all(|k| obj.contains_key(*k))
                {
                    return Err("image".into());
                }
                let digest = image["data_ref"].as_str().ok_or("blob reference")?;
                if row["key"] == code_key {
                    code.insert(digest);
                }
                used.insert(digest);
            }
        }
    }
    if code.len() != 1 {
        return Err("different ProgramData".into());
    }
    let blobs = doc["blobs"].as_object().ok_or("blobs")?;
    if used.len() != blobs.len() || !used.iter().all(|k| blobs.contains_key(*k)) {
        return Err("missing or unused blob".into());
    }
    Ok(code.first().unwrap().to_string())
}

/// Group both expiry requests on one bank and omit all caller-owned labels.
/// Historical mode keeps just the fields opened via SlotHashes for the old bank.
pub fn pack(archive: &[u8], compact: bool, history: bool) -> Check<Vec<u8>> {
    let mut source = decode(archive)?;
    let mut doc = json!({});
    for name in GROUPS {
        let edge = source
            .get_mut(name)
            .and_then(Value::as_object_mut)
            .ok_or("missing bank")?;
        if history && name == "credit" {
            edge.retain(|k, _| bank::HISTORICAL.contains(&k.as_str()));
        } else {
            for k in [
                "terms",
                "pin",
                "payer",
                "payee",
                "record",
                "tier",
                "reobserved",
            ] {
                edge.remove(k);
            }
        }
        doc[name] = Value::Object(std::mem::take(edge));
    }
    doc["blobs"] = source["blobs"].take();
    let key = references(&doc)?;
    if compact {
        let data = doc["blobs"][&key].as_str().ok_or("data")?;
        doc["blobs"][key] = Value::String(data.get(..90).ok_or("metadata length")?.to_owned());
    }
    encode(&doc)
}

/// Only the receiver selects its deployment policy and optional local ELF.
/// All original blob digests are checked after reattaching the ELF.
pub fn restore(packet: &[u8], pins: &Value, approved: Option<&[u8]>) -> Check<Value> {
    restore_decoded(decode(packet)?, pins, approved)
}

/// Also used by the browser after splitting the full archive into the two
/// bank openings and independent EVM comparison records. Avoid compressing
/// and inflating the same multi-megabyte bodies a second time.
pub(crate) fn restore_decoded(
    mut doc: Value,
    pins: &Value,
    approved: Option<&[u8]>,
) -> Check<Value> {
    let key = references(&doc)?;
    let mut blobs = doc["blobs"].take();
    if let Some(elf) = approved {
        if elf.len() > CAP || pins["anchor"]["elf"] != hex::encode(Sha256::digest(elf)) {
            return Err("local ELF".into());
        }
        let prefix = blobs[&key].as_str().ok_or("metadata")?;
        if prefix.len() != 90 {
            return Err("metadata length".into());
        }
        // The preimage is already split. Hash the raw approved ELF once
        // here instead of encoding and then decoding it for the reference.
        let restored = Sha256::new()
            .chain_update(hex_decode(prefix)?)
            .chain_update(elf)
            .finalize();
        if hex::encode(restored) != key {
            return Err("blob digest".into());
        }
        let mut text = vec![0; prefix.len() + 2 * elf.len()];
        text[..prefix.len()].copy_from_slice(prefix.as_bytes());
        hex::encode_to_slice(elf, &mut text[prefix.len()..]).map_err(|e| e.to_string())?;
        blobs[&key] = Value::String(String::from_utf8(text).map_err(|e| e.to_string())?);
    }
    for (digest, blob) in blobs.as_object().ok_or("blobs")? {
        if approved.is_some() && *digest == key {
            continue;
        }
        let bytes = hex_decode(blob.as_str().ok_or("blob bytes")?)?;
        if hex::encode(Sha256::digest(bytes)) != *digest {
            return Err("blob digest".into());
        }
    }
    let mut total = 0;
    for name in GROUPS {
        for row in doc[name]["changes"].as_array_mut().ok_or("changes")? {
            for side in ["old", "new"] {
                if let Some(image) = row[side].as_object_mut() {
                    let digest = image.remove("data_ref").ok_or("blob reference")?;
                    let data = blobs[digest.as_str().ok_or("blob reference")?]
                        .as_str()
                        .ok_or("blob")?;
                    total += data.len();
                    if total > 32 << 20 {
                        return Err("expanded size".into());
                    }
                    image.insert("data".to_owned(), Value::String(data.to_owned()));
                }
            }
        }
    }
    doc.as_object_mut().unwrap().remove("blobs");
    Ok(doc)
}
