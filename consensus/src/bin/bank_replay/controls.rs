//! Run7 and Run10 independently captured execution and EVM comparisons.
use super::*;
use sha2::{Digest, Sha256};
use sha3::Keccak256;
use std::time::Instant;

fn rejects<T>(result: Check<T>, case: &str) -> Check<()> {
    if result.is_ok() {
        return Err(format!("unexpected admission: {case}"));
    }
    Ok(())
}

pub(super) fn compare(pins: &Value, results: &Value, records: &Value) -> Check<()> {
    for name in NAMES {
        let filled = name == "credit";
        let r = &results[if filled { "fill" } else { name }];
        let data = hex::decode(records[name].as_str().ok_or("missing record")?)
            .map_err(|e| e.to_string())?;
        let leaf = Keccak256::new()
            .chain_update(b"JSP2REV1/ACCOUNT/v1")
            .chain_update(&data)
            .finalize();
        let paid = 1_000_000_000_000_000u64;
        if records[name] != r["checkpoint"]
            || pins["policy"][name]["terms"] != r["terms"]
            || r["root"] != hex::encode(leaf)
            || r["terminal_pin"] != "00".repeat(32)
            || r["maker_delta"] != if filled { 0 } else { paid }
            || r["solver_delta"] != if filled { paid } else { 0 }
        {
            return Err(format!("EVM mismatch for {name}"));
        }
    }
    Ok(())
}

fn seven(cert: &Path, base: &Path) -> Check<()> {
    let pins = read(base.join("pins.json"))?;
    let files = deployment::decode(&bytes(base.join("changes.json.gz"))?)?;
    let a = &pins["anchor"];
    let p = &pins["policy"];
    let records = run7(
        cert,
        &pins,
        |name| Ok(files[format!("{name}.json")].clone()),
        false,
    )?;
    let recovered = run7(
        cert,
        &pins,
        |name| {
            if !NAMES.contains(&name) {
                return Err("creation unavailable".into());
            }
            Ok(files[format!("{name}.json")].clone())
        },
        true,
    )?;
    if recovered["credit"] != records["fill"] {
        return Err("missed creation".into());
    }
    compare(&pins, &read(base.join("results.json"))?, &recovered)?;
    let w = &files["boundary.json"];
    let r = bank::accept(
        cert,
        &pins["boundary_anchor"],
        &pins["boundary_order"],
        w,
        false,
    )?;
    let (_, _, nanos) = bank::certified_headers(cert, &pins["boundary_anchor"], w)?;
    if u64::from_be_bytes(r[137..145].try_into().unwrap()) + 1 != nanos / 1_000_000_000 {
        return Err("clock boundary".into());
    }
    let w = &files["credit.json"];
    let zero = json!("00".repeat(32));
    let audit = |v: &Value| bank::authenticate(cert, a, v);
    let mut v = w.clone();
    for bitmap in ["", "00", "01", "02", "ff"] {
        v["bitmap"] = json!(bitmap);
        rejects(audit(&v), "bitmap")?;
    }
    for (key, val) in [
        ("block", zero.clone()),
        ("elf", zero.clone()),
        ("signature", files["fill.json"]["signature"].clone()),
        ("parent_raw", files["fill.json"]["parent_raw"].clone()),
        ("signatures", json!(w["signatures"].as_u64().unwrap() + 1)),
    ] {
        let mut v = w.clone();
        v[key] = val;
        rejects(audit(&v), key)?;
    }
    let mut v = w.clone();
    v["footer"]["parent"][1] = zero.clone();
    rejects(audit(&v), "footer parent")?;
    let mut a2 = a.clone();
    let mut v = w.clone();
    a2["version"] = json!(a["version"].as_u64().unwrap() ^ 1);
    v["version"] = a2["version"].clone();
    rejects(bank::authenticate(cert, &a2, &v), "shred version")?;
    let mut v = w.clone();
    v["changes"]
        .as_array_mut()
        .unwrap()
        .retain(|x| x["key"] != hex::encode(bank::clock()));
    rejects(audit(&v), "missing Clock")?;
    let mut v = w.clone();
    let rows = v["changes"].as_array_mut().unwrap();
    rows.push(rows.last().unwrap().clone());
    rejects(audit(&v), "duplicate key")?;
    let marker = &w["record"].as_str().unwrap()[128..192];
    let rows = w["changes"].as_array().unwrap();
    let pos = rows.iter().position(|x| x["key"] == marker).unwrap();
    let mut bogus = rows[pos].clone();
    bogus["old"] = bogus["new"].clone();
    let mut rollback = files["rollback.json"].clone();
    let changed = rollback["changes"].as_array_mut().unwrap();
    changed.push(bogus);
    changed.sort_by(|x, y| x["key"].as_str().cmp(&y["key"].as_str()));
    rejects(audit(&rollback), "cancelling term")?;
    for (k, v) in [
        ("owner", zero.clone()),
        ("data", json!("00".repeat(101))),
        ("executable", json!(true)),
    ] {
        let mut bad = w.clone();
        bad["changes"][pos]["new"][k] = v;
        rejects(audit(&bad), k)?;
    }
    rejects(
        bank::accept(cert, a, &p["credit"], w, false),
        "credit as creation",
    )?;
    for k in ["pin", "payer"] {
        let mut req = p["credit"].clone();
        req[k] = zero.clone();
        rejects(bank::accept(cert, a, &req, w, true), k)?;
    }
    let mut wrong = w.clone();
    wrong["record"] = json!("00".repeat(197));
    rejects(bank::accept(cert, a, &p["credit"], &wrong, true), "record")?;
    rejects(
        bank::accept(cert, a, &p["expire"], &files["second.json"], false),
        "other expiry",
    )?;
    println!(
        "Run7: fill, missed creation, rollback, two expiries, clock boundary and refusals passed"
    );
    Ok(())
}

fn transport(cert: &Path, pins: &Value, small: &[u8], elf: &[u8], key: &str) -> Check<()> {
    let mut bad = elf.to_vec();
    bad[0] ^= 1;
    rejects(deployment::restore(small, pins, Some(&bad)), "wrong ELF")?;
    rejects(deployment::restore(small, pins, None), "missing ELF")?;
    let mut doc = deployment::decode(small)?;
    let restore = |v: &Value| deployment::restore(&deployment::encode(v)?, pins, Some(elf));
    doc["anchor"] = pins["anchor"].clone();
    rejects(restore(&doc), "sender policy")?;
    doc.as_object_mut().unwrap().remove("anchor");
    let metadata = doc["blobs"][key].as_str().unwrap();
    let tampered = format!("ff{}", &metadata[2..]);
    doc["blobs"][key] = json!(tampered);
    rejects(restore(&doc), "wrong metadata")?;
    let new = hex::encode(
        Sha256::new()
            .chain_update(hex::decode(tampered).unwrap())
            .chain_update(elf)
            .finalize(),
    );
    let altered = doc["blobs"].as_object_mut().unwrap().remove(key).unwrap();
    doc["blobs"][&new] = altered;
    let address = hex::encode(bank::program_data()?);
    for name in ["credit", "expire"] {
        for row in doc[name]["changes"].as_array_mut().unwrap() {
            if row["key"] == address {
                for side in ["old", "new"] {
                    row[side]["data_ref"] = json!(new);
                }
            }
        }
    }
    let restored = restore(&doc)?;
    // Digest integrity now passes. Only the certified bank should stop this.
    let result = bank::authenticate(cert, &pins["anchor"], &restored["credit"]);
    if !matches!(result,Err(ref why) if why.contains("bank hash")) {
        return Err("rehashed metadata did not fail at bank hash".into());
    }
    let mut doc = deployment::decode(small)?;
    doc["blobs"].as_object_mut().unwrap().remove(key);
    rejects(restore(&doc), "missing blob")?;
    let mut doc = deployment::decode(small)?;
    let i = doc["credit"]["changes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|x| x["key"] == address)
        .unwrap();
    doc["credit"]["changes"][i]["old"]["lamports"] = json!(1);
    rejects(
        receive(cert, pins, &restore(&doc)?, false),
        "changed balance",
    )?;
    doc["credit"]["changes"][i]["old"] = Value::Null;
    rejects(restore(&doc), "missing side")?;
    doc["credit"]["changes"].as_array_mut().unwrap().remove(i);
    rejects(restore(&doc), "missing code row")?;
    Ok(())
}

fn projection(cert: &Path, pins: &Value, packet: &Value, records: &Value) -> Check<()> {
    let a = &pins["anchor"];
    let p = &pins["policy"];
    let w = &packet["expire"];
    let batch = |r: &Value| bank::observe_credits(cert, a, &[&p["expire"], r], w);
    let duplicate = bank::observe_credits(cert, a, &[&p["second"], &p["expire"], &p["second"]], w)?;
    if duplicate.len() != 3
        || duplicate[0] != duplicate[2]
        || duplicate[0] == duplicate[1]
        || records["second"] != hex::encode(duplicate[0])
        || records["expire"] != hex::encode(duplicate[1])
    {
        return Err("projection order".into());
    }
    let mut request = p["credit"].clone();
    request["outcome"] = json!("expiry");
    rejects(
        bank::observe_credits(cert, a, &[&request], &packet["credit"]),
        "fill as expiry",
    )?;
    for (k, v) in [
        ("outcome", json!("fill")),
        ("genesis", json!("00".repeat(32))),
        ("pin", p["expire"]["pin"].clone()),
        ("payee", json!("01".repeat(20))),
        ("slot", json!(11)),
    ] {
        let mut request = p["second"].clone();
        request[k] = v;
        rejects(batch(&request), k)?;
    }
    let mut opened = bank::authenticate(cert, a, w)?;
    opened
        .rows
        .retain(|r| r.key != bank::program_data().unwrap());
    rejects(bank::deployment(a, &opened), "missing code opening")?;
    let mut wrong = a.clone();
    wrong["elf"] = json!("00".repeat(32));
    rejects(
        bank::deployment(&wrong, &bank::authenticate(cert, a, w)?),
        "deployment label",
    )?;
    Ok(())
}

fn history_controls(cert: &Path, pins: &Value, mut history: Value) -> Check<()> {
    for (k, value) in [
        ("last", history["expire"]["last"].clone()),
        ("parent_inner", history["expire"]["parent_inner"].clone()),
        ("slot", json!(11)),
        ("bank", json!("00".repeat(32))),
    ] {
        let saved = history["credit"]
            .as_object_mut()
            .unwrap()
            .insert(k.into(), value);
        rejects(bank::recover(cert, pins, &history), k)?;
        if let Some(v) = saved {
            history["credit"][k] = v;
        } else {
            history["credit"].as_object_mut().unwrap().remove(k);
        }
    }
    for slot in [11, 120] {
        let mut p = pins.clone();
        p["policy"]["credit"]["slot"] = json!(slot);
        history["credit"]["slot"] = json!(slot);
        rejects(bank::recover(cert, &p, &history), "historical slot")?;
    }
    Ok(())
}

pub(super) fn run(cert: &Path, path: Option<&Path>) -> Check<()> {
    let root = Path::new(ROOT);
    let base = root.join("agave");
    seven(cert, &base)?;
    let pins = read(root.join("research/deployment/pins.json"))?;
    let archive = bytes(base.join("code-opening.json.gz"))?;
    let source = deployment::decode(&archive)?;
    let address = hex::encode(bank::program_data()?);
    let key = source["credit"]["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["key"] == address)
        .unwrap()["new"]["data_ref"]
        .as_str()
        .unwrap();
    // Test provisioning only. The receive subcommand always needs a local
    // approved ELF for compact transport and never reads this archive.
    let elf = match path {
        Some(path) => bytes(path)?,
        None => {
            hex::decode(&source["blobs"][key].as_str().unwrap()[90..]).map_err(|e| e.to_string())?
        }
    };
    let mut prior = None;
    for (compact, history) in [(false, false), (true, false), (true, true)] {
        let packet = deployment::pack(&archive, compact, history)?;
        let start = Instant::now();
        let restored = deployment::restore(&packet, &pins, compact.then_some(&elf))?;
        let records = receive(cert, &pins, &restored, history)?;
        println!(
            "Run10 compact={compact} SlotHashes={history} bytes={} receiver={:?}",
            packet.len(),
            start.elapsed()
        );
        compare(&pins, &source["results"], &records)?;
        if prior.as_ref().is_some_and(|p| p != &records) {
            return Err("transport disagreement".into());
        }
        prior = Some(records.clone());
        if history {
            history_controls(cert, &pins, restored)?;
        } else if compact {
            projection(cert, &pins, &restored, &records)?;
            transport(cert, &pins, &packet, &elf, key)?;
        }
    }
    println!("Run10: three 197-byte EVM inputs, code opening, transport, projection and SlotHashes controls passed");
    Ok(())
}
