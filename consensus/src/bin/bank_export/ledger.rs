use super::*;
use base64::{engine::general_purpose::STANDARD, Engine};
use std::process::Command;

pub struct Ledger {
    dir: tempfile::TempDir,
    live: log::Log,
    counts: BTreeMap<u64, (u64, Hash)>,
    pub version: u16,
    pub genesis: Hash,
}
fn tool(path: &Path) -> Command {
    let mut cmd = Command::new("agave-ledger-tool");
    cmd.arg("-l").arg(path);
    cmd
}
fn property(path: &Path, name: &str) -> Result<String> {
    let out = tool(path).arg(name).output()?;
    check(out.status.success(), name)?;
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}
fn counts(text: &str) -> Result<BTreeMap<u64, (u64, Hash)>> {
    let mut out = BTreeMap::new();
    for row in text
        .lines()
        .filter_map(|line| line.split_once("bank frozen: ").map(|(_, s)| s))
    {
        let field = |needle: &str| {
            row.split_once(needle)
                .and_then(|(_, s)| s.split_whitespace().next())
                .ok_or("missing freeze field")
        };
        let slot = row
            .split_whitespace()
            .next()
            .ok_or("missing slot")?
            .parse()?;
        let value = (
            field(" signature_count: ")?.parse()?,
            log::b58(field("accounts_lt_hash checksum: ")?.trim_end_matches(','))?,
        );
        check(
            out.insert(slot, value).is_none_or(|v| v == value),
            "conflicting freeze data",
        )?;
    }
    Ok(out)
}

impl Ledger {
    /// Only public genesis data and RocksDB files enter the scratch copy.
    pub fn copy(source: &Path) -> Result<Self> {
        let dir = tempfile::tempdir()?;
        let db = dir.path().join("rocksdb");
        fs::create_dir(&db)?;
        for file in ["genesis.bin", "genesis.tar.bz2"] {
            if source.join(file).exists() {
                fs::copy(source.join(file), dir.path().join(file))?;
            }
        }
        for entry in fs::read_dir(source.join("rocksdb"))? {
            let file = entry?;
            if file.file_type()?.is_file() {
                fs::copy(file.path(), db.join(file.file_name()))?;
            }
        }
        let text = fs::read_to_string(source.join("validator.log"))?;
        let live = log::Log::parse(&text)?;
        let counts = counts(&text)?;
        let genesis = log::b58(&property(dir.path(), "genesis-hash")?)?;
        let version = property(dir.path(), "shred-version")?.parse()?;
        Ok(Self {
            dir,
            live,
            counts,
            version,
            genesis,
        })
    }
    pub fn id(&self, slot: u64) -> Result<Hash> {
        self.live
            .blocks
            .get(&slot)
            .copied()
            .ok_or("missing finalized block".into())
    }
    pub fn footer(&self, slot: u64) -> Result<Value> {
        let raw = shreds::shreds(&self.dir.path().join("rocksdb"), slot)?;
        let proof = footer::compact(slot, self.version, &raw)?;
        let opened = footer::open(slot, self.version, self.id(slot)?, &proof)?;
        check(
            self.live.freezes.get(&slot) == Some(&(opened.bank, opened.last))
                && opened.parent_slot == slot - 1
                && opened.parent == self.id(slot - 1)?,
            "fork",
        )?;
        Ok(proof)
    }
    pub fn replay(&self, slot: u64) -> Result<Snapshot> {
        let out = tool(self.dir.path())
            .args([
                "accounts",
                "--include-sysvars",
                "--no-snapshot",
                "--halt-at-slot",
                &slot.to_string(),
                "--output",
                "json",
            ])
            .output()?;
        let log = String::from_utf8(out.stderr)?;
        if !out.status.success() {
            return Err(
                format!("replay {slot}: {}", log.lines().last().unwrap_or("failed")).into(),
            );
        }
        let freeze = log::Log::parse(&log)?;
        let &(bank, last) = self.live.freezes.get(&slot).ok_or("missing live freeze")?;
        let &(signatures, checksum) = self.counts.get(&slot).ok_or("missing signature count")?;
        check(
            freeze.freezes.get(&slot) == Some(&(bank, last))
                && counts(&log)?.get(&slot) == Some(&(signatures, checksum)),
            "replay disagrees with validator",
        )?;
        let accounts: Value = serde_json::from_slice(&out.stdout)?;
        let mut all = BTreeSet::new();
        let mut state = BTreeMap::new();
        for item in accounts["accounts"].as_array().ok_or("accounts")? {
            let key = log::b58(string(&item["pubkey"])?)?;
            let row = &item["account"];
            let data = STANDARD.decode(string(&row["data"][0])?)?;
            check(
                all.insert(key) && row["data"][1] == "base64" && row["space"] == data.len(),
                "account shape",
            )?;
            let lamports = row["lamports"].as_u64().ok_or("lamports")?;
            if lamports > 0 {
                state.insert(
                    key,
                    Image {
                        lamports,
                        data,
                        owner: log::b58(string(&row["owner"])?)?,
                        executable: row["executable"].as_bool().ok_or("account flag")?,
                    },
                );
            }
        }
        let rows = state
            .iter()
            .map(|(&key, img)| Change {
                key,
                old: None,
                new: Some(img.clone()),
            })
            .collect::<Vec<_>>();
        let raw = delta::update([0; 2048], &rows)?;
        let prior = self.live.freezes.get(&(slot - 1)).ok_or("parent freeze")?.0;
        let inner: Hash = Sha256::new()
            .chain_update(prior)
            .chain_update(signatures.to_le_bytes())
            .chain_update(last)
            .finalize()
            .into();
        let full: Hash = Sha256::new()
            .chain_update(inner)
            .chain_update(raw)
            .finalize()
            .into();
        check(
            blake3::hash(&raw).as_bytes() == &checksum && full == bank,
            "full-state bank",
        )?;
        Ok(Snapshot {
            state,
            raw,
            inner,
            bank,
            last,
            signatures,
        })
    }
}
