use super::*;
use base64::{engine::general_purpose::STANDARD, Engine};

pub const SLOTS: [u64; 4] = [31, 32, 63, 64];
const OTHER: &str = "ac556b7e9d1018e0c7b3ec8f6623433ee96633705e1419fd3fcaa12e397f562ebf90e988f7af644d5c6a1a58509d46a8";

pub fn decode<const N: usize>(key: &str) -> Result<[u8; N]> {
    bs58::decode(key)
        .into_vec()?
        .try_into()
        .ok()
        .context("base58 length")
}

fn delegated(doc: &Value, slot: &str, vote: [u8; 32]) -> Result<u64> {
    let rows = array(&doc["stake_images"][slot])?;
    ensure!(
        rows.len() == 2 && rows[0]["key"] != rows[1]["key"],
        "two different stakes"
    );
    let mut total = 0u64;
    for row in rows {
        decode::<32>(text(&row["key"])?)?;
        let data = STANDARD.decode(text(&row["data"])?)?;
        ensure!(
            data.len() == 200 && data[..4] == 2u32.to_le_bytes() && data[124..156] == vote,
            "delegated stake"
        );
        total = total
            .checked_add(u64::from_le_bytes(data[156..164].try_into()?))
            .context("stake overflow")?;
    }
    Ok(total)
}

// This is a controlled local replay. Keys and schedules are local observations,
// supplied to frozen-cert under the assumption of a valid original registration.
fn observations(doc: &Value) -> Result<([u64; 4], String)> {
    let s = &doc["schedule"];
    ensure!(
        s["warmup"] == false
            && s["firstNormalSlot"] == 0
            && s["firstNormalEpoch"] == 0
            && s["slotsPerEpoch"] == 32
            && s["leaderScheduleSlotOffset"] == 32,
        "wrong schedule"
    );
    ensure!(num(&doc["confirmed_by"])? < 32, "late delegation");
    let samples = array(&doc["samples"])?;
    ensure!(samples.len() == 3, "sample count");
    let mut pins = [None; 4];
    for (e, sample) in samples.iter().enumerate() {
        let observations = array(sample)?;
        ensure!(observations.len() == 4, "missing observation");
        for (i, reply) in observations.iter().enumerate() {
            ensure!(
                num(&reply["context"]["slot"])? / 32 == e as u64,
                "wrong query epoch"
            );
            let value = reply.get("value").context("missing value")?;
            if i > e + 1 {
                ensure!(value.is_null(), "future table");
                continue;
            }
            ensure!(
                value["epoch"] == i && pins[i].replace(value).is_none_or(|prior| prior == value),
                "snapshot disagreement"
            );
            let [rank] = array(&value["validators"])? else {
                bail!("not one validator")
            };
            ensure!(
                rank["rank"] == 0
                    && num(&rank["stake"])? > 0
                    && rank["stake"] == value["totalStake"],
                "one rank"
            );
        }
    }
    let tables = pins.map(|v| v.expect("three complete observations"));
    let power = tables.map(|t| t["totalStake"].as_u64().unwrap());
    let old = power[1];
    let new = power[2];
    ensure!(
        new.checked_sub(old) == Some(100_000_000_000 - 2_282_880),
        "delegation after rent"
    );
    let voter = &tables[2]["validators"][0];
    for t in tables {
        let row = &t["validators"][0];
        ensure!(
            row["blsPubkeyCompressed"] == voter["blsPubkeyCompressed"]
                && row["votePubkey"] == voter["votePubkey"],
            "voter changed"
        );
    }
    let vote = decode(text(&voter["votePubkey"])?)?;
    let before = delegated(doc, "31", vote)?;
    let after = delegated(doc, "66", vote)?;
    ensure!(before == new && after != new, "reward timing");
    for epoch in [2, 3] {
        ensure!(
            text(&doc["replayed_totals"][epoch.to_string()])?.parse::<u64>()? == power[epoch],
            "replayed total"
        );
    }
    let key = hex::encode(decode::<48>(text(&voter["blsPubkeyCompressed"])?)?);
    println!("stake fields {before} {after}\nweights {old} {new}");
    Ok((power, key))
}

pub fn check(doc: &Value, verifier: &Path) -> Result<()> {
    let (power, key) = observations(doc)?;
    let version = u16::try_from(num(&doc["version"])?)?;
    for slot in SLOTS {
        let epoch = (slot / 32) as usize;
        let p = &doc["proofs"][slot.to_string()];
        ensure!(p["version"] == version, "shred version");
        let accepts = |pk: &str, w: u64, n: u64| -> Result<bool> {
            let status = Command::new(verifier)
                .arg(pk)
                .arg(w.to_string())
                .arg(version.to_string())
                .arg(n.to_string())
                .args([
                    text(&p["block"])?,
                    text(&p["signature"])?,
                    text(&p["bitmap"])?,
                ])
                .status()?;
            match status.code() {
                Some(0) => Ok(true),
                Some(1) => Ok(false),
                _ => bail!("native verifier failure: {status}"),
            }
        };
        let w = power[epoch];
        ensure!(
            accepts(&key, w, slot)? && !accepts(&key, w, slot + 1)? && !accepts(OTHER, w, slot)?,
            "certificate controls"
        );
        ensure!(
            accepts(&key, 1, slot)?
                && accepts(&key, if slot < 64 { power[2] } else { power[1] }, slot)?,
            "sole-voter stake controls"
        );
        let opened = footer::open(slot, version, fixed(&p["block"])?, &p["footer"])
            .map_err(anyhow::Error::msg)?;
        ensure!(opened.bank == fixed(&p["bank"])?, "bank mismatch");
        if slot % 32 == 0 {
            ensure!(
                opened.parent_slot == slot - 1
                    && opened.parent == fixed(&doc["proofs"][(slot - 1).to_string()]["block"])?,
                "parent mismatch"
            );
        }
        println!(
            "slot {slot} epoch {epoch} stake {w} bank {}",
            hex::encode(opened.bank)
        );
    }
    Ok(())
}

#[test]
fn wrong_snapshot_or_late_delegation_is_not_a_boundary() {
    let doc: Value = serde_json::from_str(include_str!("../../../../epoch/boundary.json")).unwrap();
    let (weights, _) = observations(&doc).unwrap();
    assert_ne!(weights[1], weights[2]);
    for (path, bad) in [
        ("/schedule/warmup", json!(true)),
        ("/confirmed_by", json!(32)),
        ("/samples/0/2/value", doc["samples"][1][2]["value"].clone()),
        ("/samples/1/2/context/slot", json!(31)),
        ("/samples/1/2/value/validators/0/stake", json!(1)),
        ("/replayed_totals/2", json!(weights[1].to_string())),
        ("/stake_images/31", doc["stake_images"]["66"].clone()),
    ] {
        let mut changed = doc.clone();
        *changed.pointer_mut(path).unwrap() = bad;
        assert!(observations(&changed).is_err(), "accepted {path}");
    }
}
