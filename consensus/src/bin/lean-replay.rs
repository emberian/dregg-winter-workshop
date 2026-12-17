//! Cross-check signed Run10 shreds with the native deployment and settlement observation.
#[path = "lean_replay/capture.rs"]
mod capture;
#[path = "lean_replay/common.rs"]
mod common;
#[path = "lean_replay/log.rs"]
mod log;
#[path = "../../research/votor/src/bin/replay_vectors/shreds.rs"]
mod shreds;

use checkpoint_relay::{bank, deployment};
use common::{fixed, read, require, run, Result};
use flate2::read::MultiGzDecoder;
use serde_json::{json, Value};
use sha3::{Digest, Keccak256};
use std::{env, fs, io::Read, path::Path};

const PRIOR: &[u8; 194] = include_bytes!("../../research/lean-client/capture/prior.bin");
const PACKETS: [&[u8]; 4] = [
    include_bytes!("../../research/lean-client/capture/10.gz"),
    include_bytes!("../../research/lean-client/capture/11.gz"),
    include_bytes!("../../research/lean-client/capture/12.gz"),
    include_bytes!("../../research/lean-client/capture/13.gz"),
];
const POLICY: &[u8] = include_bytes!("../../research/deployment/pins.json");
const OTHER: &[u8] = include_bytes!("../../agave/pins.json");
const SOURCE: &[u8] = include_bytes!("../../agave/code-opening.json.gz");
const USAGE: &str = "lean-replay check CERTIFIED_LEAN FROZEN_CERT [CAPTURE] | extract RUN10 NEW_CAPTURE | spool RUN NEW_BLOCKS [FIRST LAST]";

fn chain(lean: &Path, input: Option<&Path>, anchor: &Value) -> Result<Vec<Value>> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let pin = match input {
        Some(src) => read(src.join("prior.bin"), 194)?,
        None => PRIOR.to_vec(),
    };
    require(
        pin == PRIOR
            && anchor["key"] == hex::encode(&pin[138..186])
            && anchor["stake"] == u64::from_le_bytes(pin[186..].try_into()?)
            && anchor["version"] == u16::from_le_bytes(pin[8..10].try_into()?),
        "rank policy or predecessor",
    )?;
    let prior = dir.join("prior.bin");
    fs::write(&prior, &pin)?;
    for (i, embedded) in PACKETS.iter().enumerate() {
        let slot = 10 + i;
        let packet = match input {
            Some(src) => read(src.join(format!("{slot}.gz")), 5_000_000)?,
            None => embedded.to_vec(),
        };
        let mut shreds = Vec::new();
        let limit = 4096 * 1203;
        MultiGzDecoder::new(&packet[..])
            .take(limit + 1)
            .read_to_end(&mut shreds)?;
        require(
            !shreds.is_empty()
                && shreds.len() as u64 <= limit
                && shreds.len().is_multiple_of(32 * 1203),
            "incomplete shred sets",
        )?;
        fs::write(dir.join(format!("{slot}.shreds")), shreds)?;
    }
    let output = run(dir, lean, &[], 0)?;
    let mut tips = Vec::new();
    for (i, line) in output.lines().enumerate() {
        let fields: Vec<_> = line.split_whitespace().collect();
        let [slot, block, bank, last] = fields.as_slice() else {
            return Err("bad handoff".into());
        };
        require(slot.parse::<usize>()? == i + 10, "out-of-order tip")?;
        for field in [block, bank, last] {
            fixed::<32>(field)?;
        }
        tips.push(json!({"slot":i+10,"block":block,"bank":bank,"last":last}));
    }
    require(tips.len() == 3, "incomplete chain")?;

    let other: Value = serde_json::from_slice(OTHER)?;
    let foreign = fixed::<48>(
        other["anchor"]["key"]
            .as_str()
            .ok_or("missing alternate key")?,
    )?;
    let rejected = |slot| -> Result<()> {
        require(
            run(dir, lean, &[], 0)?.trim() == format!("rejected {slot}"),
            "wrong refusal or partial handoff",
        )
    };
    for offset in [10, 42, 74, 106, 138] {
        let mut changed = pin.clone();
        if offset == 138 {
            changed[138..186].copy_from_slice(&foreign);
        } else {
            changed[offset..offset + 32].fill(0);
        }
        fs::write(&prior, changed)?;
        rejected(if offset == 138 { 11 } else { 10 })?;
    }
    fs::write(&prior, pin)?;
    let carrier = dir.join("13.shreds");
    let mut data = fs::read(&carrier)?;
    data[100] ^= 1;
    fs::write(&carrier, data)?;
    rejected(13)?;
    fs::rename(carrier, dir.join("absent"))?;
    rejected(13)?;
    Ok(tips)
}

fn check(lean: &Path, cert: &Path, input: Option<&Path>) -> Result<Value> {
    let pins: Value = serde_json::from_slice(POLICY)?;
    let tips = chain(lean, input, &pins["anchor"])?;
    require(
        tips[1]["bank"] == "a89f745fa8b9bb7efed8a5f175f457af486116de29db1391916b47aa1f14b4e7"
            && tips[1]["last"]
                == "541aa32da8d1f68aadfba136527c346596049621889f417518a3d1f1f358a5e4",
        "intermediate frozen bank",
    )?;
    let packet = deployment::restore(&deployment::pack(SOURCE, false, false)?, &pins, None)?;
    let results = deployment::decode(SOURCE)?["results"].take();
    let mut roots = json!({});
    for (index, names) in [(0, &["credit"][..]), (2, &["expire", "second"][..])] {
        let edge = &packet[names[0]];
        require(
            ["slot", "block", "bank", "last"]
                .iter()
                .all(|&key| edge[key] == tips[index][key]),
            "Lean and Agave tip mismatch",
        )?;
        let requests: Vec<_> = names.iter().map(|&name| &pins["policy"][name]).collect();
        let records = bank::observe_credits(cert, &pins["anchor"], &requests, edge)?;
        require(records.len() == names.len(), "incomplete projection")?;
        for (&name, record) in names.iter().zip(records) {
            let expected = &results[if name == "credit" { "fill" } else { name }];
            let root = hex::encode(
                Keccak256::new()
                    .chain_update(b"JSP2REV1/ACCOUNT/v1")
                    .chain_update(record)
                    .finalize(),
            );
            require(
                expected["checkpoint"] == hex::encode(record) && expected["root"] == root,
                "EVM input mismatch",
            )?;
            roots[name] = json!(root);
        }
    }
    Ok(json!({"tips":tips,"refusals":7,"roots":roots}))
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, lean, cert, extra @ ..] if cmd == "check" && extra.len() <= 1 => {
            let input = extra.first().map(Path::new);
            let result = check(&fs::canonicalize(lean)?, &fs::canonicalize(cert)?, input)?;
            println!("{result}");
        }
        [cmd, source, out] if cmd == "extract" => {
            capture::collect(Path::new(source), Path::new(out), None)?
        }
        [cmd, source, out, extra @ ..] if cmd == "spool" => {
            let interval = match extra {
                [] => (3, 13),
                [first, last] => (first.parse()?, last.parse()?),
                _ => return Err(USAGE.into()),
            };
            capture::collect(Path::new(source), Path::new(out), Some(interval))?;
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}
