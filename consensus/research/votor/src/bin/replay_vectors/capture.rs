use super::*;
use crate::log::Log;
use std::collections::BTreeMap;

fn metadata(log: &str) -> Result<BTreeMap<u64, (u64, [u8; 32])>> {
    let mut rows = BTreeMap::new();
    for line in log.lines().filter(|l| l.contains("bank frozen: ")) {
        let token = |label: &str| {
            line.split_once(label)
                .and_then(|(_, v)| v.split([',', ' ']).next())
                .context("bank metadata")
        };
        let slot = token("bank frozen: ")?.parse()?;
        let row = (
            token(" signature_count: ")?.parse()?,
            boundary::decode(token("accounts_lt_hash checksum: ")?)?,
        );
        ensure!(
            rows.insert(slot, row).is_none_or(|old| old == row),
            "conflicting bank metadata at {slot}"
        );
    }
    Ok(rows)
}

fn stakes(path: &Path) -> Result<Value> {
    let doc = read(path)?;
    let rows: Vec<_> = array(&doc["accounts"])?
        .iter()
        .filter(|r| r["account"]["owner"] == "Stake11111111111111111111111111111111111111")
        .map(|r| json!({"key":r["pubkey"],"data":r["account"]["data"][0]}))
        .collect();
    Ok(Value::Array(rows))
}

pub fn extract(dir: &Path) -> Result<Value> {
    let mut doc = read(&dir.join("samples.json"))?;
    let ledger = dir.join("ledger");
    let producer = fs::read_to_string(ledger.join("validator.log"))?;
    let replay = fs::read_to_string(dir.join("replay.log"))?;
    let local = Log::parse(&producer).map_err(|e| anyhow::anyhow!("{e}"))?;
    let replayed = Log::parse(&replay).map_err(|e| anyhow::anyhow!("{e}"))?;
    let a = metadata(&producer)?;
    let b = metadata(&replay)?;
    for line in replay.lines() {
        if let Some((_, s)) = line.split_once("new epoch stakes, epoch: ") {
            let (epoch, total) = s.split_once(", total_stake: ").context("epoch stakes")?;
            doc["replayed_totals"][epoch] = json!(total.trim());
        }
    }
    doc["stake_images"] =
        json!({"31":stakes(&dir.join("31.json"))?,"66":stakes(&dir.join("accounts.json"))?});
    let out = Command::new("agave-ledger-tool")
        .arg("-l")
        .arg(&ledger)
        .arg("shred-version")
        .output()?;
    ensure!(out.status.success(), "shred-version failed");
    let version = std::str::from_utf8(&out.stdout)?.trim().parse::<u16>()?;
    doc["version"] = json!(version);
    let open = |slot: u64| -> Result<_> {
        let block = *local
            .blocks
            .get(&slot)
            .context("not finalized in local log")?;
        let data =
            shreds::shreds(&ledger.join("rocksdb"), slot).map_err(|e| anyhow::anyhow!("{e}"))?;
        let witness = footer::compact(slot, version, &data).map_err(anyhow::Error::msg)?;
        let opening = footer::open(slot, version, block, &witness).map_err(anyhow::Error::msg)?;
        let tuple = Some(&(opening.bank, opening.last));
        ensure!(
            local.freezes.get(&slot) == tuple
                && replayed.freezes.get(&slot) == tuple
                && a.contains_key(&slot)
                && a.get(&slot) == b.get(&slot),
            "freeze mismatch {slot}"
        );
        Ok((block, witness, opening))
    };
    for slot in boundary::SLOTS {
        let (block, witness, opening) = open(slot)?;
        let (_, carrier, link) = open(slot + 1)?;
        ensure!(
            link.parent_slot == slot && link.parent == block,
            "carrier parent"
        );
        let marker = hex::decode(text(&carrier["shreds"][1][1])?)?;
        let position = 55 + usize::from(marker[54]);
        ensure!(marker.get(position) == Some(&1), "missing final aggregate");
        let agg = &marker[position + 1..];
        ensure!(
            agg.len() >= 138 && agg[..8] == slot.to_le_bytes() && agg[8..40] == block,
            "wrong target"
        );
        let end = 138 + usize::from(u16::from_le_bytes(agg[136..138].try_into()?));
        ensure!(agg.get(end) == Some(&0), "expected fast certificate");
        doc["proofs"][slot.to_string()] = json!({"footer":witness,"version":version,"block":hex::encode(block),
            "bank":hex::encode(opening.bank),"signature":hex::encode(&agg[40..136]),"bitmap":hex::encode(&agg[138..end])});
    }
    Ok(doc)
}
