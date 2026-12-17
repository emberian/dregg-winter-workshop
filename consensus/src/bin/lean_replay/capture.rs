//! Collect public shreds from a stopped local ledger. The validator log
//! and ranks identify this local fixture. They cannot enroll a cold reader.
use super::common::{fixed, read, require, Result};
use super::{
    log::{b58, Log},
    shreds,
};
use checkpoint_relay::footer;
use flate2::{write::GzEncoder, Compression};
use serde_json::Value;
use std::{fs, io::Write, path::Path};

pub fn collect(input: &Path, output: &Path, range: Option<(u64, u64)>) -> Result<()> {
    require(!output.try_exists()?, "destination already exists")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let staging = tempfile::tempdir_in(parent)?;
    collect_into(input, staging.path(), range)?;
    // Reserve a new output name, then replace our own empty directory on
    // Unix. A missing slot or invalid proof leaves no partial collection.
    fs::create_dir(output)?;
    fs::rename(staging.path(), output)?;
    let _ = staging.keep();
    Ok(())
}

fn collect_into(input: &Path, output: &Path, range: Option<(u64, u64)>) -> Result<()> {
    let (start, end) = range.unwrap_or((9, 13));
    require(
        start > 0 && start < end && end - start <= 4096,
        "bad contiguous interval",
    )?;
    let ledger = input.join("ledger");
    let log = Log::parse(std::str::from_utf8(&read(
        ledger.join("validator.log"),
        64 << 20,
    )?)?)?;
    let load =
        |name| -> Result<Value> { Ok(serde_json::from_slice(&read(input.join(name), 1 << 20)?)?) };
    let ranks = if input.join("ranks.json").try_exists()? {
        load("ranks.json")?
    } else {
        load("samples.json")?["samples"][0][0]["value"].take()
    };
    let [rank] = ranks["validators"]
        .as_array()
        .ok_or("missing enrolled leader")?
        .as_slice()
    else {
        return Err("expected one local validator".into());
    };
    let leader = b58(rank["nodePubkey"].as_str().ok_or("missing node")?)?;
    let mut prior = None;
    for slot in start..=end {
        let id = *log.blocks.get(&slot).ok_or("missing finalized block")?;
        let data = shreds::shreds(&ledger.join("rocksdb"), slot)?;
        let version = u16::from_le_bytes([data[0][77], data[0][78]]);
        let proof = footer::compact(slot, version, &data)?;
        let opening = footer::open(slot, version, id, &proof)?;
        require(
            log.freezes.get(&slot) == Some(&(opening.bank, opening.last))
                && opening.parent_slot == slot - 1
                && log.blocks.get(&(slot - 1)) == Some(&opening.parent),
            "different bank or ancestry",
        )?;
        if range.is_some() {
            if let Some((last, root)) = prior {
                let mut file = fs::File::create_new(output.join(format!("{slot}.block")))?;
                file.write_all(b"LSBLOCK1")?;
                for part in [leader, last, root] {
                    file.write_all(&part)?;
                }
                for packet in &data {
                    file.write_all(packet)?;
                }
            }
            prior = Some((opening.last, opening.tick_root));
        } else if slot == 9 {
            let anchor = load("anchor.json")?;
            let key = fixed::<48>(anchor["key"].as_str().ok_or("missing enrolled key")?)?;
            let weight = anchor["stake"].as_u64().filter(|n| *n > 0).ok_or("stake")?;
            require(
                anchor["version"] == version
                    && rank["stake"] == weight
                    && rank["blsPubkeyCompressed"] == bs58::encode(key).into_string(),
                "different stake table",
            )?;
            let mut pin = fs::File::create_new(output.join("prior.bin"))?;
            pin.write_all(&slot.to_le_bytes())?;
            pin.write_all(&version.to_le_bytes())?;
            for part in [id, opening.last, opening.tick_root, leader] {
                pin.write_all(&part)?;
            }
            pin.write_all(&key)?;
            pin.write_all(&weight.to_le_bytes())?;
        } else {
            let file = fs::File::create_new(output.join(format!("{slot}.gz")))?;
            let mut gzip = GzEncoder::new(file, Compression::best());
            for packet in &data {
                gzip.write_all(packet)?;
            }
            gzip.finish()?;
        }
    }
    Ok(())
}
