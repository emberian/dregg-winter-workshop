//! Offline Agave/Lean boundary checks, using the independently built verifier CLI.
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn number(v: &Value) -> Result<u64> {
    v.as_u64()
        .ok_or_else(|| format!("expected unsigned integer, got {v}").into())
}

fn field(v: &Value) -> Result<&str> {
    v.as_str()
        .ok_or_else(|| format!("expected string, got {v}").into())
}

fn fixed<const N: usize>(v: &Value) -> Result<[u8; N]> {
    let raw = hex::decode(field(v)?)?;
    if hex::encode(&raw) != field(v)? {
        return Err("noncanonical hex".into());
    }
    raw.try_into()
        .map_err(|_| format!("expected {N} bytes").into())
}

// The Lean client consumes fast finality certificates from footer bytes.
fn footer(c: &Value) -> Result<Vec<u8>> {
    let mut out = vec![1];
    out.extend(number(&c["slot"])?.to_le_bytes());
    out.extend(fixed::<32>(&c["block"])?);
    out.extend(fixed::<96>(&c["signature"])?);
    out.extend(4u16.to_le_bytes());
    out.extend(fixed::<4>(&c["bitmap"])?);
    out.extend([0; 3]); // No second aggregate or rewards.
    Ok(out)
}

fn changed(v: &Value, key: &str, value: Value) -> Value {
    let mut result = v.clone();
    result[key] = value;
    result
}

struct Check {
    native: PathBuf,
    frozen: Option<PathBuf>,
    epoch: PathBuf,
    fork: Option<PathBuf>,
    work: tempfile::TempDir,
}

impl Check {
    fn parse() -> Result<Self> {
        let mut native = None;
        let mut frozen = None;
        let mut fork = None;
        let mut epoch = Path::new(env!("CARGO_MANIFEST_DIR")).join("../epoch");
        let mut args = env::args_os().skip(1);
        while let Some(arg) = args.next() {
            let path = PathBuf::from(args.next().ok_or("missing path")?).canonicalize()?;
            match arg.to_str() {
                Some("--native") => native = Some(path),
                Some("--frozen-cert") => frozen = Some(path),
                Some("--fork") => fork = Some(path),
                Some("--epoch-dir") => epoch = path,
                _ => return Err("usage: check-epoch --native PATH [--fork DIR] [--epoch-dir DIR] [--frozen-cert PATH]".into()),
            }
        }
        Ok(Self {
            native: native.ok_or("--native requires the votor-epoch-quorum executable")?,
            frozen,
            epoch,
            fork,
            work: tempfile::tempdir()?,
        })
    }

    fn compile(&self, name: &str) -> Result<()> {
        if let Some(fork) = &self.fork {
            let status = Command::new(fork.join("bootstrap/leanc"))
                .current_dir(fork)
                .args([
                    "--whole", "--proven", "", "--kernel", "", "-I", "rt", "-I", "lib", "-I",
                    "client", "-o",
                ])
                .arg(self.work.path().join(name))
                .arg(self.epoch.join("lean").join(format!("{name}.lean")))
                .status()?;
            if !status.success() {
                return Err(format!("{name} compilation failed: {status}").into());
            }
        }
        Ok(())
    }

    fn verify(
        &self,
        schedule: &Value,
        cert: &Value,
        target: Option<&Value>,
        code: i32,
        reason: &str,
    ) -> Result<()> {
        let dir = self.work.path();
        fs::write(dir.join("authority.json"), serde_json::to_vec(schedule)?)?;
        fs::write(dir.join("cert.json"), serde_json::to_vec(cert)?)?;
        let mut command = Command::new(&self.native);
        command
            .current_dir(dir)
            .args(["verify", "authority.json", "cert.json"]);
        if let Some(t) = target {
            command
                .arg(number(&t["slot"])?.to_string())
                .arg(field(&t["block"])?);
        }
        let out = command.output()?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        if out.status.code() != Some(code) || !stderr.contains(reason) {
            return Err(format!(
                "slot {} expected {code} ({reason}), got {}: {stderr}",
                cert["slot"], out.status
            )
            .into());
        }
        Ok(())
    }

    fn lean(&self, name: &str, input: &[u8], expected: &str) -> Result<()> {
        let dir = self.work.path();
        fs::write(
            dir.join(if name == "Quorum" {
                "case.bin"
            } else {
                "captured.bin"
            }),
            input,
        )?;
        let output = Command::new(dir.join(name)).current_dir(dir).output()?;
        if !output.status.success() || output.stdout != format!("{expected}\n").as_bytes() {
            return Err(format!("{name} expected {expected}, got {output:?}").into());
        }
        Ok(())
    }

    // Non-ranked epoch files and a separate receiver request for the real Lean fork.
    fn quorum(&self, schedule: &Value, c: &Value, target: &Value, expected: &str) -> Result<()> {
        if self.fork.is_none() {
            return Ok(());
        }
        let dir = self.work.path();
        let order = [1usize, 2, 0]; // Larger key first in the tie control.
        let mut pops = Vec::new();
        for i in order {
            pops.extend(fixed::<96>(&schedule["account_bound_pops"][i])?);
        }
        fs::write(dir.join("proofs.bin"), pops)?;
        for (i, file) in ["first.stakes", "second.stakes"].into_iter().enumerate() {
            let weights = &schedule["tables"][i];
            let mut body = ((i + 1) as u64).to_le_bytes().to_vec();
            body.extend(100u64.to_le_bytes());
            for rank in order {
                body.extend(fixed::<32>(&schedule["vote_accounts"][rank])?);
                body.extend([rank as u8 + 4; 32]);
                body.extend(number(&weights[rank])?.to_le_bytes());
                body.extend(0u64.to_le_bytes());
                body.extend(fixed::<48>(&schedule["keys"][rank])?);
                body.extend([0; 32]);
            }
            fs::write(dir.join(file), body)?;
        }
        let mut request = number(&target["slot"])?.to_le_bytes().to_vec();
        request.extend(fixed::<32>(&target["block"])?);
        fs::write(dir.join("request.bin"), request)?;
        let mut row = number(&c["epoch"])?.to_le_bytes().to_vec();
        row.extend(number(&c["carrier"])?.to_le_bytes());
        row.extend(u16::try_from(number(&schedule["version"])?)?.to_le_bytes());
        row.extend(footer(c)?);
        self.lean("Quorum", &row, expected)
    }

    fn matrix(&self, schedule: &Value, cases: &[Value]) -> Result<()> {
        if schedule["first_epoch"] != 1
            || schedule["slots_per_epoch"] != 32
            || schedule["tables"] != json!([[50, 30, 20], [49, 30, 21]])
        {
            return Err("review changed schedule".into());
        }
        let mut seen = BTreeSet::new();
        let mut signed = BTreeMap::new();
        for c in cases {
            let slot = number(&c["slot"])?;
            let epoch = number(&c["epoch"])?;
            let all = match field(&c["bitmap"])? {
                "00020003" => false,
                "00030007" => true,
                _ => return Err("unexpected signer bitmap".into()),
            };
            if !matches!(slot, 63 | 64)
                || !matches!(epoch, 1 | 2)
                || c["carrier"] != slot + 1
                || !seen.insert((slot, epoch, all))
            {
                return Err("invalid boundary matrix".into());
            }
            let aggregate = footer(c)?;
            if *signed
                .entry((slot, all))
                .or_insert_with(|| aggregate.clone())
                != aggregate
            {
                return Err("aggregate changed between tables".into());
            }
            let target = all || slot == 63;
            let raw = all || epoch == 1;
            if c["accepted"] != raw || c["target_accepted"] != target {
                return Err("unexpected oracle verdict".into());
            }
            self.verify(schedule, c, Some(c), i32::from(!target), "")?;
            let table = &schedule["tables"][(epoch - 1) as usize];
            let forced = changed(schedule, "tables", json!([table, table]));
            self.verify(
                &forced,
                c,
                Some(c),
                i32::from(!raw),
                if raw { "" } else { "Not enough stake 79" },
            )?;

            let power = if all {
                100
            } else if epoch == 1 {
                80
            } else {
                79
            };
            // Target slot and epoch, carrier epoch, verified stake, total, forced,
            // selected, carrier, absent, same-epoch alternate cache, cold reset.
            let expected = format!(
                "{slot} {} 2 {power} 100 {} {} {} 0 {} {}",
                slot / 32,
                u8::from(raw),
                u8::from(target),
                u8::from(all),
                u8::from(all || slot == 64),
                u8::from(target)
            );
            self.quorum(schedule, c, c, &expected)?;
        }
        if seen.len() != 8 {
            return Err("incomplete boundary matrix".into());
        }
        println!("Agave matched 8 target and 8 forced trials. Two signers carry 80/100 at 63 and 79/100 at 64.");
        if self.fork.is_some() {
            println!("Lean agreed on all 8 trials. Borrowed same-epoch caches flipped the two-signer results. Cold selection restored both.");
        }
        Ok(())
    }

    fn controls(&self, doc: &Value, first: &Value, second: &Value) -> Result<()> {
        let other_block = changed(first, "block", json!("ff".repeat(32)));
        for request in [second, &other_block] {
            self.verify(
                doc,
                first,
                Some(request),
                1,
                "wrong requested slot or block",
            )?;
            self.quorum(doc, first, request, "wrong target")?;
        }
        self.verify(
            doc,
            &other_block,
            Some(first),
            1,
            "wrong requested slot or block",
        )?;
        let wrong_network = changed(doc, "version", json!(number(&doc["version"])? ^ 1));
        let other_slot = changed(first, "slot", json!(62));
        for (schedule, c) in [
            (doc, &other_block),
            (doc, &other_slot),
            (&wrong_network, first),
        ] {
            self.verify(schedule, c, None, 1, "")?;
            let expected = format!("{} 1 2 0 100 0 0 0 0 0 0", c["slot"]);
            self.quorum(schedule, c, c, &expected)?;
        }
        let missing = changed(doc, "tables", json!([doc["tables"][0]]));
        self.verify(&missing, second, None, 2, "")?;

        if field(&doc["keys"][2])? >= field(&doc["keys"][1])? {
            return Err("wrong tie order".into());
        }
        let tied = changed(doc, "tables", json!([[60, 20, 20], doc["tables"][1]]));
        self.verify(&tied, first, None, 1, "verify signature failed")?;
        self.quorum(&tied, first, first, "63 1 2 0 100 0 0 0 0 0 0")?;
        let remapped = changed(first, "bitmap", json!("00030005"));
        self.verify(&tied, &remapped, Some(first), 0, "")?;
        self.quorum(&tied, &remapped, first, "63 1 2 80 100 1 1 0 0 0 1")?;

        for key in ["vote_accounts", "account_bound_pops"] {
            let mut swapped = doc.clone();
            swapped[key]
                .as_array_mut()
                .ok_or("missing registration")?
                .reverse();
            self.verify(&swapped, first, None, 2, "")?;
            self.quorum(&swapped, first, first, "registration refused")?;
        }
        let dup = changed(doc, "keys", json!(vec![&doc["keys"][0]; 3]));
        self.verify(&dup, first, None, 2, "")?;
        for table in [json!([50, 30, 0]), json!([u64::MAX, 1, 1]), json!([50, 30])] {
            self.verify(&changed(doc, "tables", json!([table])), first, None, 2, "")?;
        }
        println!("Target, vote payload, authority, registration and stake controls passed. A 20/20 tie needs ranks 0 and 2.");
        Ok(())
    }

    fn captured(&self, doc: &Value) -> Result<()> {
        let data: Value = serde_json::from_slice(&fs::read(self.epoch.join("boundary.json"))?)?;
        let mut rows = Vec::new();
        let mut keys = BTreeSet::new();
        for epoch in 0..3usize {
            let ranks = data["samples"][epoch][epoch]["value"]["validators"]
                .as_array()
                .ok_or("no captured ranks")?;
            let [v] = ranks.as_slice() else {
                return Err("expected one captured voter".into());
            };
            let key = bs58::decode(field(&v["blsPubkeyCompressed"])?).into_vec()?;
            keys.insert(<[u8; 48]>::try_from(key).map_err(|_| "wrong BLS key length")?);
            rows.push([number(&v["stake"])?]);
        }
        if keys.len() != 1 {
            return Err("captured key changed".into());
        }
        let key = keys.pop_first().ok_or("missing key")?;
        let version = u16::try_from(number(&data["version"])?)?;
        let single = json!({"keys":[hex::encode(key)], "first_epoch":0, "slots_per_epoch":32,
                            "version":version, "tables": rows});
        let unit = changed(&single, "tables", json!([[1], [1], [1]]));
        let wrong_key = changed(&single, "keys", json!([doc["keys"][0]]));
        let wrong_network = changed(&single, "version", json!(version ^ 1));
        for slot in [31usize, 32, 63, 64] {
            let c = changed(&data["proofs"][slot.to_string()], "slot", json!(slot));
            self.verify(&wrong_key, &c, None, 2, "")?;
            let shifted = changed(&c, "slot", json!(slot + 1));
            let altered = changed(&c, "block", json!("00".repeat(32)));
            let stake = rows[slot / 32][0];
            // Historical enrollment is pinned to the original network in
            // votor-epoch-quorum. A changed version fails at admission.
            for (schedule, packet, weight, status) in [
                (&single, &c, stake, 0),
                (&single, &shifted, stake, 1),
                (&wrong_network, &c, stake, 2),
                (&single, &altered, stake, 1),
                (&unit, &c, 1, 0),
            ] {
                self.verify(schedule, packet, Some(packet), status, "")?;
                let network = u16::try_from(number(&schedule["version"])?)?;
                // frozen-cert takes the already enrolled key. Also test the
                // changed network at signature verification when available.
                if let Some(binary) = &self.frozen {
                    let result = Command::new(binary)
                        .args([
                            hex::encode(key),
                            weight.to_string(),
                            network.to_string(),
                            number(&packet["slot"])?.to_string(),
                        ])
                        .args([
                            field(&packet["block"])?,
                            field(&packet["signature"])?,
                            field(&packet["bitmap"])?,
                        ])
                        .output()?;
                    if result.status.code() != Some(i32::from(status != 0)) {
                        return Err(
                            format!("unexpected frozen-cert result at {slot}: {result:?}").into(),
                        );
                    }
                }
                if self.fork.is_some() {
                    let mut row = weight.to_le_bytes().to_vec();
                    row.extend(key);
                    row.extend(network.to_le_bytes());
                    row.extend(footer(packet)?);
                    self.lean("Captured", &row, if status == 0 { "yes" } else { "no" })?;
                }
            }
        }
        println!("20 captured decisions passed across slots 31/32/63/64, including weight one.");
        if self.frozen.is_some() {
            println!("frozen-cert matched every captured verdict, including wrong-version signature checks.");
        }
        Ok(())
    }

    fn run(&self) -> Result<()> {
        let output = Command::new(&self.native).arg("generate").output()?;
        if !output.status.success()
            || output.stdout != fs::read(self.epoch.join("quorum/fixture.json"))?
        {
            return Err("native fixture generation failed or bytes changed".into());
        }
        let mut doc: Value = serde_json::from_slice(&output.stdout)?;
        let cases = doc
            .as_object_mut()
            .and_then(|m| m.remove("cases"))
            .ok_or("missing cases")?;
        let cases = cases.as_array().ok_or("bad cases")?;
        self.compile("Quorum")?;
        self.matrix(&doc, cases)?;
        let find = |slot: u64| {
            cases
                .iter()
                .find(|c| c["slot"] == slot && c["bitmap"] == "00020003" && c["epoch"] == 1)
                .ok_or("missing two-voter case")
        };
        self.controls(&doc, find(63)?, find(64)?)?;
        self.compile("Captured")?;
        self.captured(&doc)?;
        if self.fork.is_none() {
            println!("Native only. Pass --fork DIR for independent Lean replay.");
        }
        Ok(())
    }
}

fn main() -> Result<()> {
    Check::parse()?.run()
}
