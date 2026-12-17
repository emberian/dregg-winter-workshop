//! Regenerate the public clock packets from a stopped Run10 ledger.
//! Usage: run10-headers --extract RUN_DIRECTORY --file NEW_OUTPUT --cert FROZEN_CERT
//! LDB names RocksDB's ldb executable. Only public header evidence is emitted.
//! The slot-2 BlockId (PRIOR) and the voter in research/deployment/pins.json are test pins,
//! held independently of the packets. The committed output is research/bank/run10-headers.json.gz.
use checkpoint_relay::{bank, footer};
use flate2::{write::GzEncoder, Compression};
use serde_json::{json, Value};
use std::{
    env,
    error::Error,
    fs::File,
    io::{Read, Write},
    path::Path,
};

#[path = "lean_replay/log.rs"]
mod log;
#[path = "run10_headers/packet.rs"]
mod packet;
#[path = "../../research/votor/src/bin/replay_vectors/shreds.rs"]
mod shreds;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const VERSION: u16 = 64091;
const START: u64 = 2;
const LAST: u64 = 13;
const PRIOR: &str = "1151fe1f1768bc86d05f34c83ca6e331f3170f24385ba48afd416500668eee16";

fn collect(directory: &Path, cert: &Path) -> Result<Vec<Value>> {
    let ledger = directory.join("ledger");
    let mut text = String::new();
    File::open(ledger.join("validator.log"))?
        .take((64 << 20) + 1)
        .read_to_string(&mut text)?;
    if text.len() > 64 << 20 {
        return Err("oversized validator log".into());
    }
    let log = log::Log::parse(&text)?;
    let pins: Value = serde_json::from_str(include_str!("../../research/deployment/pins.json"))?;
    let anchor = &pins["anchor"];
    let mut prior = [0; 32];
    hex::decode_to_slice(PRIOR, &mut prior)?;
    if log.blocks.get(&START) != Some(&prior) || anchor["version"] != VERSION {
        return Err("wrong Run10 ledger or deployment".into());
    }
    let mut items = Vec::with_capacity((LAST - START) as usize);
    let mut previous = None;
    // One pass. Slot 14 supplies slot 13's certificate but is not itself emitted.
    for slot in START + 1..=LAST + 1 {
        let id = *log.blocks.get(&slot).ok_or("missing finalized block")?;
        let raw = shreds::shreds(&ledger.join("rocksdb"), slot)?;
        if !matches!(raw.len(), 96 | 128) || raw.iter().any(|s| s[83..85] != 1u16.to_le_bytes()) {
            return Err("outside contiguous Run10 profile".into());
        }
        let proof = footer::compact(slot, VERSION, &raw)?;
        let opened = footer::open(slot, VERSION, id, &proof)?;
        if (opened.parent_slot, opened.parent) != (slot - 1, prior) {
            return Err("different predecessor".into());
        }
        if log.freezes.get(&slot) != Some(&(opened.bank, opened.last)) {
            return Err("freeze mismatch".into());
        }
        if let Some(target) = previous {
            let (signature, bitmap) = packet::fast(slot - 1, prior, &proof)?;
            let mut packet = json!({
                "slot":slot-1, "block":hex::encode(prior), "signature":signature,
                "bitmap":bitmap, "footer":target
            });
            // Reuse native admission; the public clock format excludes
            // static policy, which stays independently pinned by the reader.
            for field in ["genesis", "program", "elf", "version"] {
                packet[field] = anchor[field].clone();
            }
            bank::certified_headers(cert, anchor, &packet)?;
            let Value::Object(fields) = &mut packet else {
                unreachable!()
            };
            for field in ["genesis", "program", "elf", "version"] {
                fields.remove(field);
            }
            items.push(packet);
        }
        prior = id;
        previous = Some(proof);
    }
    Ok(items)
}

fn save(items: &[Value], path: &Path) -> Result<()> {
    let raw = serde_json::to_vec(items)?;
    if raw.len() > 65536 {
        return Err("oversized public clock archive".into());
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let file = tempfile::NamedTempFile::new_in(parent)?;
    let mut writer = GzEncoder::new(file, Compression::best());
    writer.write_all(&raw)?;
    let file = writer.finish()?;
    file.as_file().sync_all()?;
    file.persist_noclobber(path)?;
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [extract, directory, file, output, verifier, cert] = args.as_slice() else {
        return Err("expected --extract DIR --file OUTPUT --cert FROZEN_CERT".into());
    };
    if extract != "--extract" || file != "--file" || verifier != "--cert" {
        return Err("expected --extract DIR --file OUTPUT --cert FROZEN_CERT".into());
    }
    let items = collect(Path::new(directory), Path::new(cert))?;
    save(&items, Path::new(output))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_certificates_name_the_previous_block() {
        let packets: Vec<Value> = serde_json::from_reader(flate2::read::GzDecoder::new(
            &include_bytes!("../../research/bank/run10-headers.json.gz")[..],
        ))
        .unwrap();
        assert_eq!(packets.len(), 11);
        for [target, carrier] in packets.array_windows::<2>() {
            let slot = target["slot"].as_u64().unwrap();
            let mut id = [0; 32];
            hex::decode_to_slice(target["block"].as_str().unwrap(), &mut id).unwrap();
            let proof = &carrier["footer"];
            let (sig, bitmap) = packet::fast(slot, id, proof).unwrap();
            assert_eq!(target["signature"], sig);
            assert_eq!(target["bitmap"], bitmap);
            assert!(packet::fast(slot + 1, id, proof).is_err());
            assert!(packet::fast(slot, [0; 32], proof).is_err());

            let body = hex::decode(proof["shreds"][1][1].as_str().unwrap()).unwrap();
            let tag = 55 + usize::from(body[54]);
            let end = tag + 1 + 138 + bitmap.len() / 2;
            for (i, byte) in [(54, 255), (tag, 0), (tag + 137, 255), (end, 1)] {
                let mut wrong = body.clone();
                wrong[i] = byte;
                let mut altered = proof.clone();
                altered["shreds"][1][1] = json!(hex::encode(wrong));
                assert!(packet::fast(slot, id, &altered).is_err());
            }
        }
    }

    #[test]
    fn archive_is_bounded_and_never_replaces_an_existing_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.gz");
        assert!(save(&[json!("f".repeat(65536))], &path).is_err());
        assert!(!path.exists());
        save(&[json!(1)], &path).unwrap();
        assert!(save(&[json!(2)], &path).is_err());
        let restored: Vec<Value> =
            serde_json::from_reader(flate2::read::GzDecoder::new(File::open(path).unwrap()))
                .unwrap();
        assert_eq!(restored, vec![json!(1)]);
    }
}
