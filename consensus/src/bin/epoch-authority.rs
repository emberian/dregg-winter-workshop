//! Cold receiver for a single-voter Agave capture. Only verifier executables,
//! the snapshot pin, and the profile are trusted. Neither a proposed voter
//! table nor a prepopulated replay directory is an input.
use checkpoint_relay::footer;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
};

#[path = "lean_replay/common.rs"]
mod common;
use common::{fixed, read, require, run, Result};

const SNAPSHOT: &str = "snapshot-30-4und4C1Zjzxe1zNCEYS9yPkK4ikYebZ538TpG17Y7k1F.tar.zst";
const PIN: &str = "db1a2496b6c6981790aafc1fbc1b4fe61fe6094ea24fca7837cbf3fbb32236c6";
const VERSION: u16 = 19904;
const PRIOR: &[u8] = include_bytes!("../../research/epoch/authority/slot30.json");
const BOUNDARY: &[u8] = include_bytes!("../../research/epoch/boundary.json");

fn enroll(snapshot: &[u8]) -> Result<()> {
    require(
        hex::encode(Sha256::digest(snapshot)) == PIN,
        "wrong snapshot",
    )
}

fn prior_opening() -> Result<Vec<u8>> {
    let edge: Value = serde_json::from_slice(PRIOR)?;
    require(edge["version"] == VERSION, "wrong shred version")?;
    let block = fixed::<32>(edge["block"].as_str().ok_or("missing block")?)?;
    let opened = footer::open(30, VERSION, block, &edge["footer"])?;
    let mut prior = VERSION.to_le_bytes().to_vec();
    for field in [opened.tick_root, block, opened.bank, opened.last] {
        prior.extend_from_slice(&field);
    }
    Ok(prior)
}

// Parse only the fork's strict offline format. Every executed bank must
// match its signed footer, including slot 65 which carries the last vote.
fn execution(replay: &str) -> Result<Vec<[u8; 32]>> {
    let mut lines = replay.lines();
    let first = lines.next().ok_or("missing predecessor")?;
    let initial = first
        .strip_prefix("state")
        .and_then(|s| s.trim_start().strip_prefix("slot 30, bank hash "))
        .ok_or("wrong replay predecessor")?;
    let mut hashes = vec![bs58::decode(initial)
        .into_vec()?
        .try_into()
        .map_err(|_| "prior hash length")?];
    while let Some(line) = lines.next() {
        if !line.starts_with("slot ") {
            continue;
        }
        let slot = 30 + hashes.len();
        require(
            line.starts_with(&format!("slot {slot}: ")),
            "incomplete bank replay",
        )?;
        let hash = lines
            .next()
            .and_then(|s| s.strip_prefix("  bank hash  "))
            .ok_or("missing bank hash")?;
        let check = format!("  the block's {hash}  MATCH · signatures valid");
        require(
            lines.next() == Some(check.as_str()),
            "unmatched bank replay",
        )?;
        hashes.push(
            bs58::decode(hash)
                .into_vec()?
                .try_into()
                .map_err(|_| "bank hash length")?,
        );
    }
    require(hashes.len() == 36, "incomplete bank replay")?;
    Ok(hashes)
}

#[derive(Clone, PartialEq, Eq)]
struct Rank {
    key: [u8; 48],
    weight: u64,
    vote: [u8; 32],
    node: [u8; 32],
}

struct Observation {
    authority: Value,
    certificates: Vec<Value>,
}

fn derive(rows: &[&str], banks: &[[u8; 32]], scheduled: &[u8]) -> Result<Observation> {
    require(
        rows.len() == 35 && banks.len() == 36,
        "incomplete certified prefix",
    )?;
    let mut ranks = Vec::new();
    let mut certificates = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [k, block, bank, epoch, key, weight, vote, node, signature, bitmap] = fields.as_slice()
        else {
            return Err("malformed schedule row".into());
        };
        let slot = 30 + i;
        let epoch = epoch.parse::<usize>()?;
        require(
            k.parse::<usize>()? == slot && epoch == slot / 32,
            "wrong target or epoch",
        )?;
        require(
            fixed::<32>(bank)? == banks[i],
            "certified bank differs from replay",
        )?;
        fixed::<32>(block)?;
        fixed::<96>(signature)?;
        fixed::<4>(bitmap)?;
        let rank = Rank {
            key: fixed(key)?,
            weight: weight.parse()?,
            vote: fixed(vote)?,
            node: fixed(node)?,
        };
        require(rank.weight > 0, "zero stake")?;
        if ranks.len() == epoch {
            ranks.push(rank);
        } else {
            require(
                ranks.get(epoch) == Some(&rank),
                "changing rank within epoch",
            )?;
        }
        certificates.push(json!({"slot":slot,"block":block,"signature":signature,"bitmap":bitmap}));
    }
    let [first, previous, next] = ranks.as_slice() else {
        return Err("missing epoch".into());
    };
    require(
        first == previous
            && (previous.key, previous.vote, previous.node) == (next.key, next.vote, next.node),
        "unexpected rotation in this fixture",
    )?;
    require(
        scheduled.len() == 176
            && scheduled[..8] == 2u64.to_le_bytes()
            && scheduled[8..16] == next.weight.to_le_bytes()
            && scheduled[16..48] == next.vote
            && scheduled[48..80] == next.node
            && scheduled[80..88] == next.weight.to_le_bytes()
            && scheduled[96..144] == next.key,
        "wrong scheduled table",
    )?;
    let authority = json!({
        "version":VERSION, "slots_per_epoch":32, "first_epoch":0,
        "keys":[hex::encode(next.key)], "tables":[[first.weight],[previous.weight],[next.weight]],
    });
    Ok(Observation {
        authority,
        certificates,
    })
}

struct Receiver {
    dir: PathBuf,
    client: PathBuf,
    schedule: PathBuf,
    native: PathBuf,
}

impl Receiver {
    fn verify(&self, authority: &Value, cert: &Value, target: &Value, expected: i32) -> Result<()> {
        fs::write(
            self.dir.join("schedule.json"),
            serde_json::to_vec(authority)?,
        )?;
        fs::write(self.dir.join("certificate.json"), serde_json::to_vec(cert)?)?;
        let slot = target["slot"].to_string();
        let block = target["block"].as_str().ok_or("missing target block")?;
        run(
            &self.dir,
            &self.native,
            &["verify", "schedule.json", "certificate.json", &slot, block],
            expected,
        )?;
        Ok(())
    }

    fn check(
        &self,
        snapshot: &Path,
        blocks: &Path,
        boundary: &[u8],
        controls: bool,
    ) -> Result<Value> {
        let raw = read(snapshot, 1_000_000)?;
        enroll(&raw)?;
        fs::write(self.dir.join(SNAPSHOT), &raw)?;
        fs::write(self.dir.join("prior"), prior_opening()?)?;
        let local = self.dir.join("blocks");
        fs::create_dir(&local)?;
        for slot in 31..=65 {
            let name = format!("{slot}.block");
            let bytes = read(blocks.join(&name), 200_000)?;
            require(bytes.len() > 104, "short block")?;
            fs::write(local.join(name), bytes)?;
        }
        run(
            &self.dir,
            &self.client,
            &[
                "snapshot",
                "--file",
                SNAPSHOT,
                "--accounts",
                "state",
                "--workers",
                "2",
            ],
            0,
        )?;
        let computed = self.dir.join("state/replay/stakes-2.bin");
        require(
            !computed.try_exists()?,
            "future table existed before replay",
        )?;
        let replay = run(
            &self.dir,
            &self.client,
            &[
                "replay",
                "--state",
                "state",
                "--blocks",
                "blocks",
                "--count",
                "35",
                "--signatures",
                "1",
                "--require-match",
            ],
            0,
        )?;
        let banks = execution(&replay)?;
        let scheduled = read(computed, 176)?;
        let output = run(&self.dir, &self.schedule, &[], 0)?;
        let rows: Vec<_> = output.lines().collect();
        let observed = derive(&rows, &banks, &scheduled)?;
        for cert in &observed.certificates {
            self.verify(&observed.authority, cert, cert, 0)?;
        }

        // The comparison data never choose the target, ranks, or bank.
        let fixture: Value = serde_json::from_slice(boundary)?;
        for slot in [31, 32, 63, 64] {
            let proof = &fixture["proofs"][slot.to_string()];
            let cert = &observed.certificates[slot - 30];
            require(
                proof["bank"] == hex::encode(banks[slot - 30])
                    && ["block", "signature", "bitmap"]
                        .iter()
                        .all(|&k| proof[k] == cert[k]),
                "different captured boundary",
            )?;
        }
        if controls {
            self.controls(&raw, &rows, &banks, &scheduled, &observed)?;
        }
        // Slot 65 carries the last vote. Only slot 64 is returned as the tip.
        Ok(json!({
            "authority":observed.authority, "slot":64, "block":observed.certificates[34]["block"],
            "bank":hex::encode(banks[34]), "targets":observed.certificates.len(), "controls":controls,
        }))
    }

    fn controls(
        &self,
        raw: &[u8],
        rows: &[&str],
        banks: &[[u8; 32]],
        scheduled: &[u8],
        observed: &Observation,
    ) -> Result<()> {
        fn refused<T>(result: Result<T>, reason: &str) -> Result<()> {
            match result {
                Err(e) if e.to_string() == reason => Ok(()),
                _ => Err(format!("expected refusal: {reason}").into()),
            }
        }
        refused(enroll(&raw[..raw.len() - 1]), "wrong snapshot")?;
        refused(
            derive(&rows[..34], banks, scheduled),
            "incomplete certified prefix",
        )?;
        let change_row = |index, replacement: &str| {
            let mut fields: Vec<_> = rows[34].split_whitespace().collect();
            fields[index] = replacement;
            let changed = fields.join(" ");
            let mut altered = rows.to_vec();
            altered[34] = &changed;
            derive(&altered, banks, scheduled)
        };
        refused(
            change_row(2usize, &"00".repeat(32)),
            "certified bank differs from replay",
        )?;
        let authority = &observed.authority;
        let final_cert = &observed.certificates[34];
        let mut swapped = final_cert.clone();
        swapped["slot"] = json!(63);
        self.verify(authority, &swapped, &swapped, 1)?;
        self.verify(authority, final_cert, &observed.certificates[33], 1)?;

        // The stale weight still passes the sole-voter certificate alone.
        // The binding to the freshly computed schedule must reject it.
        let mut stale = authority.clone();
        stale["tables"][2] = authority["tables"][1].clone();
        self.verify(&stale, final_cert, final_cert, 0)?;
        refused(
            change_row(5usize, &stale["tables"][2][0].to_string()),
            "wrong scheduled table",
        )?;

        for (file, index, why) in [
            ("prior", 2, "bad envelope 31"),
            ("prior", 34, "different prior"),
            ("blocks/43.block", 200, "bad ancestry or certificate 43"),
            ("blocks/65.block", 200, "bad ancestry or certificate 65"),
            ("state/replay/stakes-2.bin", 0, "missing scheduled table"),
        ] {
            let path = self.dir.join(file);
            let mut data = read(&path, 200_000)?;
            *data.get_mut(index).ok_or("short control file")? ^= 1;
            fs::write(&path, &data)?;
            let response = run(&self.dir, &self.schedule, &[], 0)?;
            data[index] ^= 1;
            fs::write(path, data)?;
            require(
                response.lines().eq([why]),
                "wrong refusal or partial output",
            )?;
        }
        Ok(())
    }
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let usage =
        "epoch-authority CLIENT SCHEDULE NATIVE SNAPSHOT BLOCKS [--boundary FILE] [--controls]";
    let scratch = tempfile::tempdir()?;
    let mut next = || args.next().ok_or(usage).map(PathBuf::from);
    let receiver = Receiver {
        dir: scratch.path().canonicalize()?,
        client: next()?.canonicalize()?,
        schedule: next()?.canonicalize()?,
        native: next()?.canonicalize()?,
    };
    let snapshot = next()?;
    let blocks = next()?;
    let mut controls = false;
    let mut boundary = None;
    while let Some(flag) = args.next() {
        if flag == "--controls" && !controls {
            controls = true;
        } else if flag == "--boundary" && boundary.is_none() {
            boundary = Some(read(args.next().ok_or(usage)?, 1_000_000)?);
        } else {
            return Err(usage.into());
        }
    }
    let result = receiver.check(
        &snapshot,
        &blocks,
        boundary.as_deref().unwrap_or(BOUNDARY),
        controls,
    )?;
    println!("{result}");
    Ok(())
}
